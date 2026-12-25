import OMAStatements.S_mo_254698
import Mathlib

open OMA.S_mo_254698 in
theorem OMA.solution : type_of% @OMA.S_mo_254698.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, z⟩ hp
    change x * y - z ^ 2 + 1 = 0 at hp
    constructor
    · change y * x - (-z) ^ 2 + 1 = 0; linarith
    · change y * (x + y + 2 * z) - (-y - z) ^ 2 + 1 = 0; linarith
  · rintro ⟨x, y, z⟩
    simp [g1]
