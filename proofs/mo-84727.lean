import OMAStatements.S_mo_84727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84727.main := by
  unfold OMA.S_mo_84727.dimP OMA.S_mo_84727.dimM
  refine ⟨fun g ↦ by omega, by omega, fun g ↦ by split_ifs <;> omega, fun g f codim h ↦ by omega, fun f codim h ↦ by omega⟩
