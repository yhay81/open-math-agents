import OMAStatements.S_mo_431967
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431967.main := by
  intro f hf hnn x hx
  have h1 : IntervalIntegrable (fun t : ℝ => Real.exp 1 * f t) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hf).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ => f t * Real.exp (Real.exp (x * t)))
      MeasureTheory.volume 0 1 :=
    (hf.mul (Real.continuous_exp.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  calc Real.exp 1 * ∫ t in (0 : ℝ)..1, f t
      = ∫ t in (0 : ℝ)..1, Real.exp 1 * f t := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ t in (0 : ℝ)..1, f t * Real.exp (Real.exp (x * t)) := by
        refine intervalIntegral.integral_mono_on (by norm_num) h1 h2 ?_
        intro t ht
        have hft : 0 ≤ f t := hnn t ht
        have hexp : Real.exp 1 ≤ Real.exp (Real.exp (x * t)) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ x * t := mul_nonneg hx ht.1
          calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
            _ ≤ Real.exp (x * t) := Real.exp_le_exp.mpr this
        linarith [mul_le_mul_of_nonneg_left hexp hft]
