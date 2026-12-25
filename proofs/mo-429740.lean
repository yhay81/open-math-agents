import OMAStatements.S_mo_429740
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429740.main := by
  refine ⟨by decide, fun b ↦ by omega, fun b χ hχ ↦ by omega, fun Sha _ _ ξ ↦ Subsingleton.elim ξ 0⟩
