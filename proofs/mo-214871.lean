import OMAStatements.S_mo_214871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ y₁ y₂ hx hy
    by_contra h
    push_neg at h
    nlinarith [h.1, h.2]
  · intro m hm h
    rcases h with h | h <;> linarith
