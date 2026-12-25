import OMAStatements.S_mo_278039
import Mathlib

namespace OMA.P_mo_278039

open OMA.S_mo_278039
open scoped TensorProduct

end OMA.P_mo_278039

open OMA.P_mo_278039 OMA.S_mo_278039 in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_278039.main := by
  intro X Y Z _ _ _ _ R _ U V W _ _ _ _ _ _ f g a b c y z P Q M x₁ x₂
  refine ⟨?_, ?_, rfl, ⟨{
    toFun := fun h =>
      { toFun := fun u =>
          { toFun := fun v => h (u ⊗ₜ[R] v)
            map_add' := fun v₁ v₂ => by rw [TensorProduct.tmul_add, map_add]
            map_smul' := fun r v => by rw [TensorProduct.tmul_smul, map_smul]; rfl }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => by simp [TensorProduct.add_tmul]
        map_smul' := fun r u => LinearMap.ext fun v => by
          change h ((r • u) ⊗ₜ[R] v) = r • h (u ⊗ₜ[R] v)
          rw [← TensorProduct.smul_tmul', map_smul] }
    invFun := fun h => TensorProduct.lift h
    left_inv := fun h => TensorProduct.ext' fun u v => rfl
    right_inv := fun h => LinearMap.ext fun u => LinearMap.ext fun v => rfl
    map_add' := fun h₁ h₂ => rfl
    map_smul' := fun r h => rfl }⟩, ?_, ?_, ?_⟩
  · unfold fShriek fStar
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [Function.comp_apply, hx]
  · unfold fShriek
    simp_rw [Finset.sum_filter]
    have hlhs : (∑ y' : Y, if g y' = z then ∑ x : X, if f x = y' then a x else 0 else 0) =
        ∑ y' : Y, ∑ x : X, if g y' = z ∧ f x = y' then a x else 0 :=
      Finset.sum_congr rfl fun y' _ => by
        by_cases h : g y' = z <;> simp [h]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (f x)]
    · by_cases h : g (f x) = z <;> simp [Function.comp_apply, h]
    · intro y' _ hy'
      simp [hy'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · constructor
    · rintro h y' ⟨x, rfl, hx⟩; exact h x hx
    · intro h x hx; exact h (f x) ⟨x, rfl, hx⟩
  · constructor
    · rintro h y' hy' x rfl; exact h x hy'
    · intro h x hx; exact h (f x) hx x rfl
  · constructor
    · intro h
      classical
      have := h (fun x => if x = x₁ then (1 : ℝ) else 0)
      change (if x₁ = x₁ then (1 : ℝ) else 0) = (if x₂ = x₁ then (1 : ℝ) else 0) at this
      by_contra hne
      rw [if_pos rfl, if_neg (Ne.symm hne)] at this
      exact one_ne_zero this
    · rintro rfl _; rfl
