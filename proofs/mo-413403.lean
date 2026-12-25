import OMAStatements.S_mo_413403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_413403.main := by
  intro a z₀ lo hi f hz z
  have hfac : ∀ t : ℝ, Complex.exp (a * ((t : ℂ) - z)) * f t =
      Complex.exp (a * (z₀ - z)) * (Complex.exp (a * ((t : ℂ) - z₀)) * f t) := by
    intro t
    have hexp : a * ((t : ℂ) - z) = a * (z₀ - z) + a * ((t : ℂ) - z₀) := by ring
    rw [hexp, Complex.exp_add, mul_assoc]
  simp_rw [hfac]
  rw [intervalIntegral.integral_const_mul, hz, mul_zero]
