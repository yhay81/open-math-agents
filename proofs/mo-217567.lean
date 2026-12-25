import OMAStatements.S_mo_217567
import Mathlib

open OMA.S_mo_217567

theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x h0 h1
  have hx : x ≠ 0 := h0.ne'
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr h1.ne'
  constructor
  · simp only [g]
    ring
  · simp only [g]
    field_simp [hx, h1x]
    ring
