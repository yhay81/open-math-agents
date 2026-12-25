import OMAStatements.S_mse_5102549
import Mathlib

open OMA.S_mse_5102549

theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hcont hper r hr hlb
  let h : ℝ → ℝ := fun t => rho (t + Real.pi / 2) - rho t
  have hhcont : Continuous h :=
    (hcont.comp (continuous_id.add continuous_const)).sub hcont
  have hpi2 : h (Real.pi / 2) = -h 0 := by
    dsimp only [h]
    have h1 : Real.pi / 2 + Real.pi / 2 = 0 + Real.pi := by ring
    rw [h1, hper 0]
    ring
  have hex : ∃ t : ℝ, h t = 0 := by
    by_cases h0 : h 0 ≤ 0
    · have h1 : 0 ≤ h (Real.pi / 2) := by linarith
      rcases intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        hhcont.continuousOn ⟨h0, h1⟩ with ⟨t, _, ht⟩
      exact ⟨t, ht⟩
    · have h1 : h (Real.pi / 2) ≤ 0 := by linarith
      rcases intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        hhcont.continuousOn ⟨h1, le_of_not_ge h0⟩ with ⟨t, _, ht⟩
      exact ⟨t, ht⟩
  rcases hex with ⟨t, ht⟩
  have hrho : rho (t + Real.pi / 2) = rho t := sub_eq_zero.mp ht
  have hrho_pi : rho (t + Real.pi) = rho t := hper t
  have hrho_3pi2 : rho (t + Real.pi * (3 / 2)) = rho t := by
    rw [show t + Real.pi * (3 / 2) = (t + Real.pi / 2) + Real.pi by ring, hper, hrho]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [point, quarterTurn, hrho, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  · ext
    · simp only [point, quarterTurn, hrho, hrho_pi, Real.cos_add_pi, Real.sin_add_pi_div_two]
      ring
    · simp only [point, quarterTurn, hrho, hrho_pi, Real.sin_add_pi, Real.cos_add_pi_div_two]
  · ext
    · simp only [point, quarterTurn, hrho_pi, hrho,
        show t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi by ring,
        hper, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      ring
    · simp only [point, quarterTurn, hrho_pi, hrho,
        show t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi by ring,
        hper, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  · simp only [sqDist, point, hrho, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have hsq : (rho t * Real.cos t - rho t * -Real.sin t) ^ 2 +
        (rho t * Real.sin t - rho t * Real.cos t) ^ 2 =
        2 * rho t ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [hsq, Real.sin_sq_add_cos_sq, mul_one]
    have hrt : r ≤ rho t := hlb t
    nlinarith
