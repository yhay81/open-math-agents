import OMAStatements.S_mo_230490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · intro h
    have hx : x ≠ 0 := fun hx0 => ha (by rw [← h, hx0, zero_mul])
    exact ⟨hx, (eq_div_iff hx).mpr (by rw [mul_comm, h])⟩
  · rintro ⟨hx, rfl⟩
    exact mul_div_cancel₀ a hx
