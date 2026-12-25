import OMAStatements.S_mo_153004
import Mathlib

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_153004.main := by
  constructor
  · intro x y hy
    have hpos : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hp : HasDerivAt (fun t : ℝ => x ^ 2 + (y + t) ^ 2) (2 * y) 0 := by
      have h0 : HasDerivAt (fun t : ℝ => y + t) 1 0 := (hasDerivAt_id 0).const_add y
      have h1 : HasDerivAt (fun t : ℝ => (y + t) ^ 2) (2 * y) 0 := by
        simpa using h0.fun_pow 2
      simpa using h1.const_add (x ^ 2)
    have hm : HasDerivAt (fun t : ℝ => x ^ 2 + (y - t) ^ 2) (-(2 * y)) 0 := by
      have h0 : HasDerivAt (fun t : ℝ => y - t) (-1) 0 := by
        have := (hasDerivAt_const (0 : ℝ) y).fun_sub (hasDerivAt_id 0)
        simpa using this
      have h1 : HasDerivAt (fun t : ℝ => (y - t) ^ 2) (-(2 * y)) 0 := by
        simpa [mul_comm] using h0.fun_pow 2
      simpa using h1.const_add (x ^ 2)
    have hlogp : HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + (y + t) ^ 2))
        (2 * y / (x ^ 2 + y ^ 2)) 0 := by
      simpa using hp.log (by simpa using hpos)
    have hlogm : HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + (y - t) ^ 2))
        (-(2 * y) / (x ^ 2 + y ^ 2)) 0 := by
      simpa using hm.log (by simpa using hpos)
    have hsub := (hlogp.sub hlogm).div_const (4 * Real.pi)
    refine hsub.congr_deriv ?_
    field_simp [hpos, hpi]
    ring
  · set f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.1 / (Real.pi * (p.2 ^ 2 + p.1 ^ 2)))
    have hmeas : Measurable f := by
      refine ENNReal.measurable_ofReal.comp ?_
      exact measurable_fst.div (measurable_const.mul ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2)))
    have hprod : (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) =
        (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) := by
      rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
    rw [hprod, lintegral_prod f hmeas.aemeasurable]
    set c : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * Real.pi))
    have hinner : ∀ y ∈ Ioi (0 : ℝ), c ≤ ∫⁻ x : ℝ, f (y, x) := by
      intro y hy
      have hy0 : 0 < y := hy
      set cy : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * Real.pi * y))
      have hle1 : ∫⁻ x : ℝ in Icc 0 y, cy ≤ ∫⁻ x : ℝ in Icc 0 y, f (y, x) := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
        apply ENNReal.ofReal_le_ofReal
        have hsq : x ^ 2 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith [hx.1, hx.2]
        have hden_pos : 0 < Real.pi * (x ^ 2 + y ^ 2) :=
          mul_pos Real.pi_pos (by nlinarith)
        have hden_le : Real.pi * (x ^ 2 + y ^ 2) ≤ 2 * Real.pi * y ^ 2 := by
          nlinarith [Real.pi_pos]
        have heq : 1 / (2 * Real.pi * y) = y / (2 * Real.pi * y ^ 2) := by
          field_simp [hy0.ne', Real.pi_ne_zero]
        rw [heq]
        exact div_le_div_of_nonneg_left hy0.le hden_pos hden_le
      have hval : ∫⁻ x : ℝ in Icc 0 y, cy = c := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero,
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * Real.pi * y))]
        congr 1
        field_simp [hy0.ne', Real.pi_ne_zero]
      have hle2 : ∫⁻ x : ℝ in Icc 0 y, f (y, x) ≤ ∫⁻ x : ℝ, f (y, x) :=
        setLIntegral_le_lintegral _ _
      exact hval ▸ hle1.trans hle2
    have hge : ∫⁻ y : ℝ in Ioi 0, c ≤ ∫⁻ y : ℝ in Ioi 0, ∫⁻ x : ℝ, f (y, x) :=
      setLIntegral_mono' measurableSet_Ioi hinner
    have hc_pos : c ≠ 0 := by
      simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top hc_pos] at hge
    exact top_unique hge
