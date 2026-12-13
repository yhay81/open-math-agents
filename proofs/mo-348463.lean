import OMAStatements.S_mo_348463
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open OMA.S_mo_348463

theorem OMA.solution : type_of% @OMA.S_mo_348463.main := by
  intro x v dt hdt
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2dt : 0 < 2 * dt := by linarith
  have hnorm_pos : 0 < Real.sqrt (2 * Real.pi * dt) := Real.sqrt_pos.mpr (by positivity)
  have hdens_pos : ∀ m y : ℝ, 0 < gaussDensity m dt y := fun m y =>
    mul_pos (inv_pos.mpr hnorm_pos) (Real.exp_pos _)
  constructor
  · have hlog : ∀ y : ℝ,
        Real.log (gaussDensity (x + v * dt) dt y / gaussDensity x dt y) =
          v * (y - (x + v * dt)) + (1 / 2 : ℝ) * v ^ 2 * dt := by
      intro y
      have hratio : gaussDensity (x + v * dt) dt y / gaussDensity x dt y =
          Real.exp (v * (y - (x + v * dt)) + (1 / 2 : ℝ) * v ^ 2 * dt) := by
        simp only [gaussDensity]
        rw [mul_div_mul_left _ _ (inv_ne_zero hnorm_pos.ne'), ← Real.exp_sub]
        congr 1
        field_simp [hdt.ne']
        ring
      rw [hratio, Real.log_exp]
    simp_rw [hlog]
    -- Shift variable u = y - (x + v * dt)
    have hshift :
        (∫ y : ℝ, gaussDensity (x + v * dt) dt y *
          (v * (y - (x + v * dt)) + (1 / 2 : ℝ) * v ^ 2 * dt)) =
        ∫ u : ℝ, (Real.sqrt (2 * Real.pi * dt))⁻¹ * Real.exp (-(1 / (2 * dt)) * u ^ 2) *
          (v * u + (1 / 2 : ℝ) * v ^ 2 * dt) := by
      have h1 := MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
        (fun y : ℝ => (Real.sqrt (2 * Real.pi * dt))⁻¹ * Real.exp (-(1 / (2 * dt)) * y ^ 2) *
          (v * y + (1 / 2 : ℝ) * v ^ 2 * dt)) (x + v * dt)
      rw [← h1]
      congr 1
      ext y
      simp only [gaussDensity]
      congr 2
      ring
    rw [hshift]
    set b : ℝ := 1 / (2 * dt)
    have hb : 0 < b := div_pos one_pos h2dt
    have hsplit :
        (fun u : ℝ => (Real.sqrt (2 * Real.pi * dt))⁻¹ * Real.exp (-b * u ^ 2) *
          (v * u + (1 / 2 : ℝ) * v ^ 2 * dt)) =
        (fun u : ℝ => ((Real.sqrt (2 * Real.pi * dt))⁻¹ * v) * (u * Real.exp (-b * u ^ 2)) +
          ((Real.sqrt (2 * Real.pi * dt))⁻¹ * ((1 / 2 : ℝ) * v ^ 2 * dt)) *
            Real.exp (-b * u ^ 2)) := by
      ext u; ring
    rw [hsplit]
    have hint1 : MeasureTheory.Integrable
        (fun u : ℝ => ((Real.sqrt (2 * Real.pi * dt))⁻¹ * v) * (u * Real.exp (-b * u ^ 2))) :=
      (integrable_mul_exp_neg_mul_sq hb).const_mul _
    have hint2 : MeasureTheory.Integrable
        (fun u : ℝ => ((Real.sqrt (2 * Real.pi * dt))⁻¹ * ((1 / 2 : ℝ) * v ^ 2 * dt)) *
          Real.exp (-b * u ^ 2)) :=
      (integrable_exp_neg_mul_sq hb).const_mul _
    rw [MeasureTheory.integral_add hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hodd : (∫ u : ℝ, u * Real.exp (-b * u ^ 2)) = 0 := by
      have hneg := MeasureTheory.Measure.integral_comp_mul_left
        (fun u : ℝ => u * Real.exp (-b * u ^ 2)) (-1 : ℝ)
      have hfun : (fun u : ℝ => (-1 * u) * Real.exp (-b * (-1 * u) ^ 2)) =
          (fun u : ℝ => -(u * Real.exp (-b * u ^ 2))) := by
        ext u; ring_nf
      rw [hfun, MeasureTheory.integral_neg] at hneg
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
      linarith
    have hgauss : (∫ u : ℝ, Real.exp (-b * u ^ 2)) = Real.sqrt (2 * Real.pi * dt) := by
      rw [integral_gaussian b]
      congr 1
      simp only [b]
      field_simp [hdt.ne']
    rw [hodd, hgauss, mul_zero, zero_add]
    field_simp [hnorm_pos.ne']
  · have hzero : ∀ y : ℝ,
        gaussDensity (x + v * dt) dt y *
          Real.log (gaussDensity (x + v * dt) dt y / gaussDensity (x + v * dt) dt y) = 0 := by
      intro y
      rw [div_self (hdens_pos _ _).ne', Real.log_one, mul_zero]
    simp_rw [hzero]
    simp
