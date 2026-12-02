import OMAStatements.S_mo_261176
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_261176.main := by
  exact fun f hf hm => MeasureTheory.lintegral_iSup hf hm
