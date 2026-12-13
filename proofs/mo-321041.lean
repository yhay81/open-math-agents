import OMAStatements.S_mo_321041
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped Topology

namespace OMA.P_mo_321041

private lemma norm_cexp_neg_I_mul (z : ℂ) (x : ℝ) :
    ‖Complex.exp (-Complex.I * z * (x : ℂ))‖ = Real.exp (z.im * x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma norm_exp_real_mul (b x : ℝ) (w : ℂ) :
    ‖(Real.exp (b * |x|) : ℂ) * w‖ = Real.exp (b * |x|) * ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma hasDerivAt_integrand (z : ℂ) (x : ℝ) (w : ℂ) :
    HasDerivAt (fun s : ℂ => Complex.exp (-Complex.I * s * (x : ℂ)) * w)
      ((-Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * z * (x : ℂ)) * w) z := by
  have h1 : HasDerivAt (fun s : ℂ => -Complex.I * s * (x : ℂ)) (-Complex.I * 1 * (x : ℂ)) z :=
    ((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (x : ℂ)
  have h2 := (h1.cexp).mul_const w
  exact h2.congr_deriv (by ring)

end OMA.P_mo_321041

theorem OMA.solution : type_of% @OMA.S_mo_321041.main := by
  intro a ha f hfm hint z₀ hz₀
  change |z₀.im| < a at hz₀
  set r := (|z₀.im| + a) / 2
  set b := (r + a) / 2
  set δ := r - |z₀.im|
  set c := b - r
  have hr : |z₀.im| < r := by dsimp [r]; linarith
  have hrb : r < b := by dsimp [r, b]; linarith
  have hba : b < a := by dsimp [r, b]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hb_int : Integrable (fun x : ℝ => (Real.exp (b * |x|) : ℂ) * f x) volume := hint b hba
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable
      (fun x : ℝ => Complex.exp (-Complex.I * z * (x : ℂ)) * f x) volume := by
    intro z
    have hcont : Continuous (fun x : ℝ => Complex.exp (-Complex.I * z * (x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hcont.aestronglyMeasurable.mul hfm
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ => (-Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * z₀ * (x : ℂ)) * f x)
      volume := by
    have hcont : Continuous
        (fun x : ℝ => (-Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * z₀ * (x : ℂ))) :=
      (continuous_const.mul Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    exact hcont.aestronglyMeasurable.mul hfm
  have hF_int : Integrable
      (fun x : ℝ => Complex.exp (-Complex.I * z₀ * (x : ℂ)) * f x) volume := by
    refine Integrable.mono' hb_int.norm (hF_meas z₀) ?_
    filter_upwards with x
    rw [norm_mul, OMA.P_mo_321041.norm_cexp_neg_I_mul, OMA.P_mo_321041.norm_exp_real_mul]
    have hle : z₀.im * x ≤ b * |x| := by
      have h1 : z₀.im * x ≤ |z₀.im| * |x| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |z₀.im| * |x| ≤ b * |x| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
      linarith
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hle) (norm_nonneg _)
  have h_bound : ∀ᵐ x : ℝ ∂volume, ∀ z ∈ Metric.ball z₀ δ,
      ‖(-Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * z * (x : ℂ)) * f x‖ ≤
        c⁻¹ * ‖(Real.exp (b * |x|) : ℂ) * f x‖ := by
    refine Filter.Eventually.of_forall fun x z hz => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have him : |z.im| < r := by
      have hsub : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
      have htri : |z.im| ≤ |z.im - z₀.im| + |z₀.im| := by
        simpa [sub_add_cancel] using abs_add_le (z.im - z₀.im) z₀.im
      linarith
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, OMA.P_mo_321041.norm_cexp_neg_I_mul,
      OMA.P_mo_321041.norm_exp_real_mul]
    have hx_le : |x| ≤ c⁻¹ * Real.exp (c * |x|) := by
      have hexp : c * |x| ≤ Real.exp (c * |x|) := by
        linarith [Real.add_one_le_exp (c * |x|)]
      calc
        |x| = c⁻¹ * (c * |x|) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * Real.exp (c * |x|) := mul_le_mul_of_nonneg_left hexp (by positivity)
    have hzx : Real.exp (z.im * x) ≤ Real.exp (r * |x|) := by
      apply Real.exp_le_exp.2
      have h1 : z.im * x ≤ |z.im| * |x| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |z.im| * |x| ≤ r * |x| :=
        mul_le_mul_of_nonneg_right him.le (abs_nonneg x)
      linarith
    have hprod : |x| * Real.exp (z.im * x) ≤ c⁻¹ * Real.exp (b * |x|) := by
      calc
        |x| * Real.exp (z.im * x)
            ≤ (c⁻¹ * Real.exp (c * |x|)) * Real.exp (r * |x|) :=
              mul_le_mul hx_le hzx (Real.exp_pos _).le (by positivity)
        _ = c⁻¹ * (Real.exp (c * |x|) * Real.exp (r * |x|)) := by ring
        _ = c⁻¹ * Real.exp (b * |x|) := by
              rw [← Real.exp_add]
              congr 2
              ring
    calc
      |x| * Real.exp (z.im * x) * ‖f x‖
          ≤ (c⁻¹ * Real.exp (b * |x|)) * ‖f x‖ :=
            mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = c⁻¹ * (Real.exp (b * |x|) * ‖f x‖) := by ring
  have hdiff : ∀ᵐ x : ℝ ∂volume, ∀ z ∈ Metric.ball z₀ δ,
      HasDerivAt (fun s : ℂ => Complex.exp (-Complex.I * s * (x : ℂ)) * f x)
        ((-Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * z * (x : ℂ)) * f x) z :=
    Filter.Eventually.of_forall fun x z _ => OMA.P_mo_321041.hasDerivAt_integrand z x (f x)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hδ)
    (Filter.Eventually.of_forall hF_meas)
    hF_int
    hF'_meas
    h_bound
    (hb_int.norm.const_mul c⁻¹)
    hdiff
  exact hres.2.differentiableAt.differentiableWithinAt
