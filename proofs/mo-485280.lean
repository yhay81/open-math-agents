import OMAStatements.S_mo_485280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_485280.main := by
  intro E V _ _ _ _ _ _ _ _
  have hmul : Module.finrank ℚ E * Module.finrank E V = Module.finrank ℚ V :=
    Module.finrank_mul_finrank ℚ E V
  have hpos : 0 < Module.finrank ℚ E := Module.finrank_pos
  refine ⟨hmul, ?_, fun h2 ↦ ⟨by rw [← hmul, h2, mul_comm], ⟨Module.finrank ℚ E, by rw [← hmul, h2]; ring⟩⟩⟩
  constructor
  · intro heq
    have h1 : Module.finrank ℚ E * Module.finrank E V = Module.finrank ℚ E * 1 := by
      rw [hmul, mul_one, heq]
    exact Nat.eq_of_mul_eq_mul_left hpos h1
  · intro h1
    rw [← hmul, h1, mul_one]
