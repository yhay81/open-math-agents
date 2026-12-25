import OMAStatements.S_mo_97652
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_97652.main := by
  simp only [OMA.S_mo_97652.hilbCI, OMA.S_mo_97652.hilbSurf, OMA.S_mo_97652.hilbP3]
  refine ⟨fun d t ↦ by ring, fun d ↦ by ring, by norm_num, ?_⟩
  intro d e t
  exact ⟨by ring, by ring, by ring⟩
