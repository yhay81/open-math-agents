import OMAStatements.S_mo_116947
import Mathlib

open OMA.S_mo_116947 in
theorem OMA.solution : type_of% @OMA.S_mo_116947.main := by
  have hmass_add : ∀ D E : ℝ →₀ ℕ, massOf (D + E) = massOf D + massOf E := fun D E => by
    unfold massOf
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hmom_add : ∀ D E : ℝ →₀ ℕ, momentOf (D + E) = momentOf D + momentOf E := fun D E => by
    unfold momentOf
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)
  have hmass_comp : ∀ D : ℝ →₀ ℕ, massOf (compress D) = massOf D := fun D => by
    simp [massOf, compress]
  have hmom_comp : ∀ D : ℝ →₀ ℕ, momentOf (compress D) = momentOf D := fun D => by
    unfold momentOf compress center
    rw [Finsupp.sum_single_index (by simp)]
    by_cases hm : massOf D = 0
    · have hD0 : D = 0 := by
        ext x
        by_contra hne
        have hmem : x ∈ D.support := Finsupp.mem_support_iff.mpr hne
        have hpos : 0 < D x := Nat.pos_of_ne_zero hne
        have hle : D x ≤ massOf D := by
          unfold massOf Finsupp.sum
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        omega
      subst hD0
      simp [massOf]
    · have hm0 : (massOf D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      field_simp [hm0]
      rfl
  refine ⟨hmass_comp, ?_, ?_⟩
  · intro D E
    unfold compress
    have hm_eq : massOf (compress D + compress E) = massOf (D + E) := by
      rw [hmass_add, hmass_comp, hmass_comp, ← hmass_add]
    have hmo_eq : momentOf (compress D + compress E) = momentOf (D + E) := by
      rw [hmom_add, hmom_comp, hmom_comp, ← hmom_add]
    change Finsupp.single (center (D + E)) (massOf (D + E)) =
      Finsupp.single (center (compress D + compress E)) (massOf (compress D + compress E))
    rw [hm_eq]
    congr 1
    unfold center
    rw [hm_eq, hmo_eq]
  · intro p q
    unfold compress center
    have hm : massOf (Finsupp.single p 1 + Finsupp.single q 1) = 2 := by
      rw [hmass_add]; simp [massOf]
    have hmo : momentOf (Finsupp.single p 1 + Finsupp.single q 1) = p + q := by
      rw [hmom_add]; simp [momentOf]
    rw [hm, hmo]
    congr 1
    ring
