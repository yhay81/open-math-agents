import OMAStatements.S_mo_458321
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi hlo hhi
  constructor <;> intro h <;> exact ⟨by linarith, by linarith, by ring⟩
