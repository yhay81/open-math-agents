import OMAStatements.S_mo_297439
import Mathlib

open OMA.S_mo_297439 in
theorem OMA.solution : type_of% @OMA.S_mo_297439.main := by
  intro z w
  simp [Complex.normSq_apply]
  ring
