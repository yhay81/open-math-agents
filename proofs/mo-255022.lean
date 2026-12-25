import OMAStatements.S_mo_255022
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  refine ⟨?_, by ring⟩
  unfold OMA.S_mo_255022.S
  have h1' : p + q * y * x - y ≠ 0 := by rwa [mul_assoc, mul_comm y x, ← mul_assoc]
  have h2' : p + q * y * x - x ≠ 0 := by rwa [mul_assoc, mul_comm y x, ← mul_assoc]
  field_simp [h1, h2, h1', h2']
