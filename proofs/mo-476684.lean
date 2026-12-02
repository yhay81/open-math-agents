import OMAStatements.S_mo_476684
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_476684.main := by
  exact fun a b => polynomialFunctions_closure_eq_top a b
