import OMAStatements.S_mo_335960
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    simp [OMA.S_mo_335960.fraction, OMA.S_mo_335960.partialSum, Finset.sum_range_succ]
    field_simp
    ring
  | succ n ih =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    set y : ℝ := (n : ℝ) + 4 - ((n : ℝ) + 2) / x
    have hy : 2 ≤ y := by
      have hdiv : ((n : ℝ) + 2) / x ≤ ((n : ℝ) + 2) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hx
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hstep := ih y hy
    change OMA.S_mo_335960.fraction n y = _
    rw [hstep]
    have hps : OMA.S_mo_335960.partialSum (n + 1 + 1) =
        OMA.S_mo_335960.partialSum (n + 1) + 1 / ((n + 2).factorial : ℝ) := by
      simp [OMA.S_mo_335960.partialSum, Finset.sum_range_succ]
    rw [hps]
    have hfac : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hfac_ne : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hden1 : ((n + 1 : ℕ) : ℝ) * y + 1 - ((n + 1 : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * (y - 1) + 1 := by
        have h1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      linarith
    have hden2 : ((n + 1 + 1 : ℕ) : ℝ) * x + 1 - ((n + 1 + 1 : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) * (x - 1) + 1 := by
        have h1 : (0 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      linarith
    rw [show n + 1 + 1 = n + 2 by omega] at *
    rw [hfac]
    have hcast1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast1] at hden1 ⊢
    rw [hcast2] at hden2 ⊢
    have hcore : (y - 1) / (((n : ℝ) + 1) * y + 1 - ((n : ℝ) + 1)) =
        1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) * (x - 1) / (((n : ℝ) + 2) * x + 1 - ((n : ℝ) + 2)) := by
      have hden1_val : ((n : ℝ) + 1) * y + 1 - ((n : ℝ) + 1) =
          ((n : ℝ) + 2) * (((n : ℝ) + 2) * x + 1 - ((n : ℝ) + 2)) / x := by
        dsimp only [y]; field_simp [hx0]; ring
      have hnum_val : y - 1 = ((((n : ℝ) + 2) * x + 1 - ((n : ℝ) + 2)) + (x - 1)) / x := by
        dsimp only [y]; field_simp [hx0]; ring
      rw [hnum_val, hden1_val, div_div_div_cancel_right₀ hx0, add_div]
      set A : ℝ := ((n : ℝ) + 2) * x + 1 - ((n : ℝ) + 2)
      have hA : A ≠ 0 := hden2
      change A / (((n : ℝ) + 2) * A) + (x - 1) / (((n : ℝ) + 2) * A) =
        1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) * (x - 1) / A
      field_simp [hn2_ne, hA]
    calc OMA.S_mo_335960.partialSum (n + 1) +
          1 / ((n + 1).factorial : ℝ) * (y - 1) / (((n : ℝ) + 1) * y + 1 - ((n : ℝ) + 1))
        = OMA.S_mo_335960.partialSum (n + 1) +
          1 / ((n + 1).factorial : ℝ) * ((y - 1) / (((n : ℝ) + 1) * y + 1 - ((n : ℝ) + 1))) := by ring
      _ = OMA.S_mo_335960.partialSum (n + 1) +
          1 / ((n + 1).factorial : ℝ) * (1 / ((n : ℝ) + 2) +
            1 / ((n : ℝ) + 2) * (x - 1) / (((n : ℝ) + 2) * x + 1 - ((n : ℝ) + 2))) := by rw [hcore]
      _ = OMA.S_mo_335960.partialSum (n + 1) +
          1 / (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) +
          1 / (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) * (x - 1) /
            (((n : ℝ) + 2) * x + 1 - ((n : ℝ) + 2)) := by
          field_simp [hfac_ne, hn2_ne, hden2]; ring
