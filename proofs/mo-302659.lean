import OMAStatements.S_mo_302659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302659.main := by
  intro R M G _ _ _ p ρ hinj ⟨x, hx⟩
  refine ⟨fun g y => ⟨ρ g y, by rw [map_smul]⟩, ?_⟩
  rintro ⟨e, hmem, hfix⟩
  have h1 : p • e x = p • x := by
    rw [← map_smul, hfix x]
  have h2 : e x = x := hinj h1
  obtain ⟨y, hy⟩ := hmem x
  exact hx y (hy.symm.trans h2)
