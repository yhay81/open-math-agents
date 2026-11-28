import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! A two-dimensional specialization of the Jamison–Brouwer–Schrijver
affine hyperplane bound, using the finite-field sum proof. -/
namespace Erdos142PlaneBlocking
open Finset
variable {p : ℕ} [Fact p.Prime]
abbrev F (p : ℕ) := ZMod p
abbrev Plane (p : ℕ) := F p × F p

noncomputable def moment (B : Finset (Plane p)) (b₀ : Plane p)
    (i j : ℕ) : F p := ∑ u, ∑ v, u^i*v^j *
      ∏ b ∈ B, (1-(b.1-b₀.1)*u-(b.2-b₀.2)*v)

theorem vanish (B : Finset (Plane p)) (b₀ : Plane p) (i j : ℕ)
    (deg : B.card+i+j<2*(p-1)) : moment B b₀ i j=0 := by
  classical
  induction B using Finset.induction_on generalizing i j with
  | empty =>
    simp only [card_empty,zero_add] at deg
    have one (n:ℕ) (h:n<p-1) : ∑ u : F p,u^n=0 :=
      FiniteField.sum_pow_lt_card_sub_one (F p) n (by simpa [F,ZMod.card] using h)
    simp only [moment,prod_empty,mul_one,←Finset.mul_sum,←Finset.sum_mul]
    rcases (show i<p-1 ∨ j<p-1 by omega) with h|h
    · rw [one _ h,zero_mul]
    · rw [one _ h,mul_zero]
  | @insert b S h ih =>
    rw [card_insert_of_notMem h] at deg
    have expand : moment (insert b S) b₀ i j = moment S b₀ i j -
        (b.1-b₀.1)*moment S b₀ (i+1) j - (b.2-b₀.2)*moment S b₀ i (j+1) := by
      simp only [moment,prod_insert h,Finset.mul_sum,←Finset.sum_sub_distrib,pow_succ]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [expand,ih i j (by omega),ih (i+1) j (by omega),ih i (j+1) (by omega)]
    ring

/-- It suffices to be met by the level-one translates of all nonzero
functionals through a single chosen point of the set. -/
theorem blocking (B : Finset (Plane p)) (b₀ : Plane p) (mem : b₀∈B)
    (hit : ∀ u v : F p, u≠0 ∨ v≠0 →
      ∃ b∈B,(b.1-b₀.1)*u+(b.2-b₀.2)*v=1) :
    2*(p-1)+1≤B.card := by
  classical
  by_contra! small
  let S := B.erase b₀
  have hdeg : S.card+0+0<2*(p-1) := by
    have hn := Finset.card_pos.mpr ⟨b₀,mem⟩
    dsimp [S]
    rw [card_erase_of_mem mem]
    omega
  have z := vanish S b₀ 0 0 hdeg
  have prod (u v : F p) : (∏ b∈S,(1-(b.1-b₀.1)*u-(b.2-b₀.2)*v)) =
      if u=0 ∧ v=0 then 1 else 0 := by
    split_ifs with h
    · obtain ⟨rfl,rfl⟩ := h
      simp
    · obtain ⟨b,hb,e⟩ := hit u v (by tauto)
      apply Finset.prod_eq_zero (mem_erase.mpr ⟨?_,hb⟩)
      · linear_combination -e
      · rintro rfl
        simp at e
  have sep (u v : F p) : (if u=0 ∧ v=0 then (1:F p) else 0) =
      (if u=0 then 1 else 0)*(if v=0 then 1 else 0) := by
    by_cases hu : u=0 <;> by_cases hv : v=0 <;> simp [hu,hv]
  simp only [moment,pow_zero,one_mul,prod,sep,←Finset.mul_sum,←Finset.sum_mul] at z
  simp at z

end Erdos142PlaneBlocking
#print axioms Erdos142PlaneBlocking.blocking
