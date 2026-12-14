import OMAStatements.S_mo_451119
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Proof for MathOverflow 451119: factoring out `exp(-r)` and using `Complex.exp_nat_mul`
and `Complex.exp_eq_exp_ℂ` evaluates the Poisson characteristic series to
`exp(r * (exp(I * ⟪u, h⟫) - 1))`.
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_451119.main := by
  intro d r u h
  let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (@inner ℝ _ _ u h : ℂ))
  have hterm : ∀ n : ℕ,
      (Complex.exp (-(r : ℂ)) * (r : ℂ) ^ n / (n.factorial : ℂ)) *
        Complex.exp (Complex.I * (@inner ℝ _ _ u ((n : ℝ) • h) : ℂ)) =
      Complex.exp (-(r : ℂ)) * (z ^ n / (n.factorial : ℂ)) := by
    intro n
    have hinner : (@inner ℝ _ _ u ((n : ℝ) • h) : ℂ) = (n : ℂ) * (@inner ℝ _ _ u h : ℂ) := by
      rw [inner_smul_right]
      push_cast
      rfl
    rw [hinner]
    have hexp : Complex.exp (Complex.I * ((n : ℂ) * (@inner ℝ _ _ u h : ℂ))) =
        (Complex.exp (Complex.I * (@inner ℝ _ _ u h : ℂ))) ^ n := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    dsimp [z]
    rw [mul_pow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  have htsum : (∑' n : ℕ, z ^ n / (n.factorial : ℂ)) = Complex.exp z := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [htsum, ← Complex.exp_add]
  congr 1
  dsimp [z]
  ring
