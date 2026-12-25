import OMAStatements.S_mo_381382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381382.main := by
  intro t s ht
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have h2 : (1 + t) ^ 2 ≠ 0 := by positivity
  refine ⟨by field_simp [h1], by field_simp [h2]; ring, ?_⟩
  field_simp [h1, h2]
  ring
