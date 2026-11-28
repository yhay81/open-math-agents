import CyclicFiberPowers
import Mathlib.Algebra.Order.Chebyshev

namespace Erdos142DeterministicSelf

open Finset Erdos142FiberCRT Erdos142AffineSampling Erdos142AffineCardMeans
open scoped Classical
variable {F : Type*} [Field F] [Fintype F]

theorem sum_translate (f : F→ℝ) (a : F) : ∑ x : F, f (x+a) = ∑ x : F, f x :=
  Equiv.sum_comp (Equiv.addRight a) f

set_option maxHeartbeats 1000000 in
theorem shifted_dot (S : Finset F) (v i j : F) :
    (∑ x : F, indicator S (x+i*v)*indicator S (x+j*v)) =
      ((starts S S ((j-i)*v)).card:ℝ) := by
  let h := (j-i)*v
  calc
    _ = ∑ x : F, (fun y => indicator S y*indicator S (y+h)) (x+i*v) := by
      apply sum_congr rfl
      intro x _
      have hh : x+i*v+h=x+j*v := by dsimp [h]; ring
      simp only [hh]
    _ = ∑ y : F, indicator S y*indicator S (y+h) :=
      sum_translate (fun y => indicator S y*indicator S (y+h)) (i*v)
    _ = _ := by simpa only [indicator,h] using indicator_dot S S ((j-i)*v)

/-- Removing the zero-slope diagonal from the L² dilation fibers. -/
theorem dilation_count (S : Finset F) (v i j : F) :
    ((starts (fiber S (j-i,0)) (fiber S (j-i,0)) v).card:ℝ) =
      ((starts S S ((j-i)*v)).card:ℝ) - (if i=j then (S.card:ℝ) else 0) := by
  by_cases eq : i=j
  · subst j
    simp [fiber,starts]
  · have h : j-i≠0 := sub_ne_zero.mpr (fun h => eq h.symm)
    simp only [if_neg eq, sub_zero]
    apply Nat.cast_inj.mpr
    apply Finset.card_bij' (fun x _ => (j-i)*x) (fun y _ => (j-i)⁻¹*y)
    · intro x hx
      simpa [starts_mem,fiber,h,mul_add] using hx
    · intro x hx
      simpa [starts_mem,fiber,h,mul_add,←mul_assoc] using hx
    · intro x _
      simp [h]
    · intro x _
      simp [h]

set_option maxHeartbeats 1000000 in
/-- One deterministic list of |I|² slopes supplies every self-shift. -/
theorem all_shifts (I S : Finset F) (size : 2*(Fintype.card F : ℝ) ≤ I.card*(S.card:ℝ))
    (v : F) :
    (I.card:ℝ)^2*(S.card:ℝ)^2/(2*(Fintype.card F:ℝ)) ≤
      ∑ i ∈ I, ∑ j ∈ I, ((starts (fiber S (j-i,0)) (fiber S (j-i,0)) v).card:ℝ) := by
  let L := (I.card:ℝ)
  let s := (S.card:ℝ)
  let p := (Fintype.card F:ℝ)
  let Y := fun x : F => ∑ i ∈ I, indicator S (x+i*v)
  have hy : ∑ x : F, Y x = L*s := by
    dsimp [Y,L,s]
    rw [sum_comm]
    simp [sum_translate,sum_indicator]
  have hy₂ : ∑ x : F, (Y x)^2 =
      ∑ i ∈ I, ∑ j ∈ I, ((starts S S ((j-i)*v)).card:ℝ) := by
    calc
      _ = ∑ x : F, ∑ i ∈ I, ∑ j ∈ I, indicator S (x+i*v)*indicator S (x+j*v) := by
        simp only [Y,pow_two,sum_mul,mul_sum]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        exact mul_comm _ _
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x : F, indicator S (x+i*v)*indicator S (x+j*v) := by
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := by simp only [shifted_dot]
  have cs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=Y)
  have bound : (L*s)^2 ≤ p*(∑ x : F,(Y x)^2) := by simpa [p,hy] using cs
  have diag : (∑ i ∈ I, ∑ j ∈ I, (if i=j then (S.card:ℝ) else 0)) = L*s := by
    simp [L,s]
  have eq : (∑ i∈I,∑ j∈I, ((starts (fiber S (j-i,0)) (fiber S (j-i,0)) v).card:ℝ)) =
      (∑ x : F, (Y x)^2)-L*s := by
    simp only [dilation_count,sum_sub_distrib,diag,hy₂]
  rw [eq]
  change L^2*s^2/(2*p) ≤ _
  have hp : 0<p := by dsimp [p]; positivity
  apply (div_le_iff₀ (by positivity : 0<2*p)).mpr
  have sh : 2*p≤L*s := size
  nlinarith only [bound,mul_nonneg (show 0≤L*s by dsimp [L,s]; positivity) (sub_nonneg.mpr sh)]
end Erdos142DeterministicSelf
#print axioms Erdos142DeterministicSelf.all_shifts
