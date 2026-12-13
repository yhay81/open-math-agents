import OMAStatements.S_mo_291031
import Mathlib.RingTheory.SimpleModule.Basic

theorem OMA.solution : type_of% @OMA.S_mo_291031.main := by
  intro A _
  constructor
  · intro hA M _ _
    exact inferInstance
  · intro hall
    exact hall A
