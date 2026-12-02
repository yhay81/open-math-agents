import OMAStatements.S_mo_308678
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_308678.main := by
  exact fun G _ p _ _ => card_sylow_modEq_one p G
