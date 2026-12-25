import OMAStatements.S_mo_234111
import Mathlib

open OMA.S_mo_234111

theorem OMA.solution : type_of% @OMA.S_mo_234111.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro m hm
  interval_cases m <;> decide +kernel
