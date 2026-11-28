import Mathlib.LinearAlgebra.Vandermonde
import Mathlib
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A nonconstant frequency pair in a degree-t random-polynomial trial
can survive at most one displacement, even when the shape is arbitrary. -/
namespace Erdos142LocalPattern
open Finset
variable {p s : ℕ} [Fact p.Prime]
abbrev F (p : ℕ) := ZMod p

def moment (e a : Fin s → F p) (j:ℕ) := ∑ i, a i*(e i)^j

def translateMoment (M : ℕ → F p) (z : F p) (j : ℕ) :=
  ∑ i∈range (j+1), (j.choose i:F p)*z^(j-i)*M i

def survives (e a b : Fin s → F p) (z : F p) : Prop :=
  ∀ j : ℕ, j ≤ s → moment e a j+translateMoment (moment e b) z j=0

lemma next_term (M:ℕ→F p) (j:ℕ) (lower:∀ i<j,M i=0) (z:F p) :
    translateMoment M z (j+1) = ((j+1:ℕ):F p)*z*M j + M (j+1) := by
  unfold translateMoment
  rw [sum_range_succ,sum_range_succ]
  have vanish : (∑ i ∈ range j, ((j+1).choose i:F p)*z^(j+1-i)*M i)=0 :=
    sum_eq_zero fun i hi => by rw [lower i (mem_range.mp hi),mul_zero]
  rw [vanish]
  simp [Nat.choose_succ_self_right]

theorem one_displacement {e a b : Fin s → F p} (distinct : Function.Injective e)
    (hs : s<p) (nonzero : a≠0 ∨ b≠0) {z w : F p}
    (hz : survives e a b z) (hw : survives e a b w) : z=w := by
  by_contra hzw
  have low : ∀ j<s, moment e b j=0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have earlier : ∀ i<j, moment e b i=0 := fun i hi => ih i hi (hi.trans hj)
      have eqz := hz (j+1) hj
      have eqw := hw (j+1) hj
      rw [next_term _ j earlier] at eqz eqw
      have c : ((j+1:ℕ):F p)≠0 := by
        intro zero
        have hval := congrArg ZMod.val zero
        rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hval
        omega
      have product : (((j+1:ℕ):F p)*(z-w))*moment e b j=0 := by
        linear_combination eqz-eqw
      exact (mul_eq_zero.mp product).resolve_left (mul_ne_zero c (sub_ne_zero.mpr hzw))
  have bb : b=0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct (fun i => low i i.isLt)
  have aa : a=0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct
    intro i
    have hh := hz i i.isLt.le
    simpa [bb,moment,translateMoment] using hh
  exact nonzero.elim (fun h => h aa) (fun h => h bb)

/-- Fourier absolute-sum estimate from the uniqueness of surviving shifts. -/
theorem sum_norm_exceptions {ι G : Type*} [Fintype ι] [Fintype G]
    (c : ι → ℂ) (keep : ι → G → Prop) [∀ i,DecidablePred (keep i)]
    (unique : ∀ i x y, keep i x → keep i y → x=y) :
    (∑ z:G, ‖∑ i:ι, (if keep i z then c i else 0)‖) ≤ ∑ i:ι, ‖c i‖ := by
  classical
  calc
    _ ≤ ∑ z:G, ∑ i:ι, ‖if keep i z then c i else 0‖ := by
      apply sum_le_sum
      intro z _
      apply norm_sum_le
    _ = ∑ i:ι, ∑ z:G, ‖if keep i z then c i else 0‖ := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      by_cases yes : ∃ z, keep i z
      · obtain ⟨z,hz⟩ := yes
        rw [Finset.sum_eq_single z]
        · simp [hz]
        · intro y _ hy
          simp [show ¬keep i y from fun h => hy (unique i y z h hz)]
        · simp
      · simp [show ∀ z,¬keep i z from fun z h => yes ⟨z,h⟩]

end Erdos142LocalPattern
#print axioms Erdos142LocalPattern.one_displacement
#print axioms Erdos142LocalPattern.sum_norm_exceptions
