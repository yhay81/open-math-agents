import OMAStatements.S_mo_81667
import Mathlib

/-!
A direct application of the corresponding Mathlib theorems (Lagrange, Dirichlet, Fermat).
-/

theorem OMA.solution : type_of% @OMA.S_mo_81667.main := by
  exact fun n => Nat.sum_four_squares n
