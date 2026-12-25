import OMAStatements.S_mo_250671
import Mathlib

open OMA.S_mo_250671 in
theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  have h4 : (4 : ZMod 4) = 0 := by decide
  have hsimp : ((b ^ 2 - 4 * a * c : ℤ) : ZMod 4) = (b : ZMod 4) ^ 2 := by
    push_cast
    rw [h4]
    ring
  rw [hsimp]
  generalize (b : ZMod 4) = z
  fin_cases z <;> decide
