import OMAStatements.S_mo_281142
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_281142.main := by
  exact fun _ _ _ p f => exists_extension_norm_eq p f
