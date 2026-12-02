import OMAStatements.S_mo_301738
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  exact fun f a b hab hf ha hb => intermediate_value_Icc hab hf ⟨ha, hb⟩
