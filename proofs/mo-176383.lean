import OMAStatements.S_mo_176383
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_176383.main := by
  intro K V F _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro q g₁ g₂
    refine ⟨by ext v; rfl, by ext v; rfl, ?_⟩
    constructor
    · intro hsurj y
      obtain ⟨v, hv⟩ := hsurj y
      exact ⟨g₁ v, hv⟩
    · intro hsurj y
      obtain ⟨w, hw⟩ := hsurj y
      exact ⟨g₁.symm w, by change q (g₁ (g₁.symm w)) = y; rw [g₁.apply_symm_apply, hw]⟩
  · intro q α hsurj hfix
    ext y
    obtain ⟨v, rfl⟩ := hsurj y
    exact hfix v
  · intro q c v
    exact (map_smul q c v).symm
