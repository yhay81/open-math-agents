import OMAStatements.S_mo_45610
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_45610.main := by
  exact fun _ _ _ _ _ _ _ _ _ _ f => LinearMap.bijective_or_eq_zero f
