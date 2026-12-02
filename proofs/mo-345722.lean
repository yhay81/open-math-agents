import OMAStatements.S_mo_345722
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_345722.main := by
  exact fun _ _ _ _ _ P => Sylow.card_eq_index_normalizer P
