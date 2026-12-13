import OMAStatements.S_mo_135526
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_135526

theorem OMA.solution : type_of% @OMA.S_mo_135526.main := by
  intro n x y
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, hermitePoly, pow_zero, pow_one, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hpow : (2 : ℝ) ^ (n + 1 + 1) = 2 * (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ']
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [hermitePoly, hfac, hpow]
    field_simp [h2, hnf, hn1]
    ring
