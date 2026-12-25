import OMAStatements.S_mo_315215
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W _ hWV
  constructor
  · intro h
    have h1 := congr_arg (fun M => W * M * V) h
    have hl : W * ((V * A * W) * (V * B * W)) * V = A * B := by
      calc W * ((V * A * W) * (V * B * W)) * V
          = (W * V) * A * (W * V) * B * (W * V) := by simp only [mul_assoc]
        _ = A * B := by rw [hWV, one_mul, mul_one, mul_one]
    have hr : W * ((V * B * W) * (V * A * W)) * V = B * A := by
      calc W * ((V * B * W) * (V * A * W)) * V
          = (W * V) * B * (W * V) * A * (W * V) := by simp only [mul_assoc]
        _ = B * A := by rw [hWV, one_mul, mul_one, mul_one]
    rw [hl, hr] at h1
    exact h1
  · intro h
    calc (V * A * W) * (V * B * W)
        = V * A * (W * V) * B * W := by simp only [mul_assoc]
      _ = V * (A * B) * W := by rw [hWV, mul_one, mul_assoc V A B]
      _ = V * (B * A) * W := by rw [h]
      _ = V * B * (W * V) * A * W := by rw [hWV, mul_one, mul_assoc V B A]
      _ = (V * B * W) * (V * A * W) := by simp only [mul_assoc]
