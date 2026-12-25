import OMAStatements.S_mo_286774
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286774.main := by
  intro K V W _ _ _ _ _ _ D F Q
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    have hinf : F ⊓ LinearMap.ker D ≤ F ⊓ Q := inf_le_inf_left F hle
    exact ⟨hinf, Submodule.finrank_mono hinf⟩
  · intro heq; rw [heq]
  · rw [add_comm]
    exact Submodule.finrank_sup_add_finrank_inf_eq F (LinearMap.ker D)
