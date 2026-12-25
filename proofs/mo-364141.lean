import OMAStatements.S_mo_364141
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C hC
  have h1 : (∫ r : ℝ in 0..1, r) = 1 / 2 := by
    rw [integral_id]; norm_num
  have h2 : ∀ ρ : ℝ, (∫ r : ℝ in 0..ρ, r) = ρ ^ 2 / 2 := by
    intro ρ; rw [integral_id]; ring
  have h3 : (∫ ρ : ℝ in 0..1, (∫ r : ℝ in 0..ρ, r) ^ 2 / ρ) = 1 / 16 := by
    have heq : Set.EqOn (fun ρ : ℝ => (∫ r : ℝ in 0..ρ, r) ^ 2 / ρ)
        (fun ρ : ℝ => ρ ^ 3 / 4) (Set.uIoc (0 : ℝ) 1) := by
      intro ρ hρ
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hρ
      have hne : ρ ≠ 0 := ne_of_gt hρ.1
      dsimp only
      rw [h2 ρ]; field_simp; ring
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun ρ hρ => heq hρ))]
    simp only [intervalIntegral.integral_div, integral_pow]
    norm_num
  rw [h1, h3] at hC
  linarith
