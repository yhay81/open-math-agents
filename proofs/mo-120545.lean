import OMAStatements.S_mo_120545
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_120545.main := by
  intro a b c d u v x h1 h2
  have hmul : (u / (a + b * x) + v / (c + d * x)) * ((a + b * x) * (c + d * x)) =
      u * (c + d * x) + v * (a + b * x) := by
    rw [add_mul, ← mul_assoc, div_mul_cancel₀ _ h1,
      mul_comm (a + b * x) (c + d * x), ← mul_assoc, div_mul_cancel₀ _ h2]
  rw [← hmul, mul_eq_zero]
  simp [h1, h2]
