import OMAStatements.S_mo_381308
import Mathlib

open OMA.S_mo_381308 in
theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h1 : (n : ℝ) + Real.sqrt n + 1 ≤ ((n + 1 : ℕ) : ℝ) + Real.sqrt (n + 1 : ℕ) := by
    push_cast
    have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hfl : ⌊(n : ℝ) + Real.sqrt n⌋₊ + 1 ≤ ⌊((n + 1 : ℕ) : ℝ) + Real.sqrt (n + 1 : ℕ)⌋₊ := by
    have hnn : 0 ≤ (n : ℝ) + Real.sqrt n := by positivity
    rw [← Nat.floor_add_one hnn]
    exact Nat.floor_mono h1
  omega
