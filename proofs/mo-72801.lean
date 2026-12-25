import OMAStatements.S_mo_72801
import Mathlib

open OMA.S_mo_72801 in
theorem OMA.solution : type_of% @OMA.S_mo_72801.main := by
  intro x₁ x₂ y₁ y₂ h12 h1y1
  have h1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h12
  have h2 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have h3 : x₁ - y₁ ≠ 0 := sub_ne_zero.mpr h1y1
  refine ⟨?_, ?_, ?_, ?_, h3⟩ <;> (field_simp [h1, h2]; ring)
