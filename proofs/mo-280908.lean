import OMAStatements.S_mo_280908
import Mathlib

open OMA.S_mo_280908

theorem OMA.solution : type_of% @OMA.S_mo_280908.main := by
  intro a b c d hac hbd had hbc
  unfold cr
  have h1 : a - d ≠ 0 := sub_ne_zero.mpr had
  have h2 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h3 : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have h4 : a - c ≠ 0 := sub_ne_zero.mpr hac
  field_simp [h1, h2, h3, h4]
