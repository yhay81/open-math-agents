import OMAStatements.S_mo_263428
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263428.main := by
  exact Stirling.tendsto_stirlingSeq_sqrt_pi
