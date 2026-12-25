import OMAStatements.S_mo_345657
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345657.main := by
  constructor
  · intro K _ G _ V NS _ _ _ _ _ ρ cl
    dsimp only
    intro hle
    exact ⟨Submodule.finrank_mono hle,
      ⟨fun h ↦ Submodule.eq_of_le_of_finrank_eq hle h, fun h ↦ by rw [h]⟩⟩
  · intro K _ _ d α q
    dsimp only
    let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ α i = q)
    let F : (Fin d → K) →ₗ[K] (Fin d → K) :=
      { toFun := fun v i ↦ α i * v i
        map_add' := fun u v ↦ funext fun i ↦ by simp [mul_add]
        map_smul' := fun c v ↦ funext fun i ↦ by simp [mul_left_comm] }
    let e : LinearMap.ker (F - q • LinearMap.id) ≃ₗ[K] (S → K) :=
      { toFun := fun v i ↦ v.1 i.1
        invFun := fun w ↦ ⟨fun i ↦ if hi : i ∈ S then w ⟨i, hi⟩ else 0, by
          rw [LinearMap.mem_ker]
          funext i
          change α i * (if hi : i ∈ S then w ⟨i, hi⟩ else 0) -
            q * (if hi : i ∈ S then w ⟨i, hi⟩ else 0) = 0
          by_cases hi : i ∈ S
          · have hα : α i = q := (Finset.mem_filter.mp hi).2
            rw [dif_pos hi, hα, sub_self]
          · rw [dif_neg hi, mul_zero, mul_zero, sub_self]⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          apply Subtype.ext; funext i
          by_cases hi : i ∈ S
          · simp [hi]
          · simp only [dif_neg hi]
            have hne : α i - q ≠ 0 := fun h0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, sub_eq_zero.mp h0⟩)
            have hvi : α i * v i - q * v i = 0 := congrFun (LinearMap.mem_ker.mp hv) i
            have hmul : (α i - q) * v i = 0 := by linear_combination hvi
            exact ((mul_eq_zero.mp hmul).resolve_left hne).symm
        right_inv := fun w ↦ by funext ⟨i, hi⟩; simp [hi]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]
