import OMAStatements.S_mo_245013
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245013.main := by
  refine ⟨fun p hp => hp.2, ⟨(0, 1), ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hy0, hy1⟩
  refine ⟨(x - 1, y), (x + 1, y), ⟨hy0, hy1⟩, ⟨hy0, hy1⟩, ?_, by ring, by ring⟩
  intro h; have := congr_arg Prod.fst h; linarith
