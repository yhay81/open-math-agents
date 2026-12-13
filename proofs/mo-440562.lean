import OMAStatements.S_mo_440562
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_440562 MeasureTheory

namespace OMA.P_mo_440562

private lemma integral_gaussPDF_zero {v : ℝ} (hv : 0 < v) :
    ∫ y : ℝ, gaussPDF 0 v y = 1 := by
  unfold gaussPDF
  rw [integral_const_mul]
  have hfun : (fun y : ℝ => Real.exp (-(y - 0) ^ 2 / (2 * v))) =
      fun y : ℝ => Real.exp (-(1 / (2 * v)) * y ^ 2) := by
    funext y
    congr 1
    ring
  rw [hfun, integral_gaussian (1 / (2 * v))]
  have hdiv : Real.pi / (1 / (2 * v)) = 2 * Real.pi * v := by
    have hvne : v ≠ 0 := ne_of_gt hv
    field_simp [hvne]
  rw [hdiv]
  have hpos : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  field_simp [ne_of_gt hpos]

private lemma integrable_gaussPDF_zero {v : ℝ} (hv : 0 < v) :
    Integrable (fun y : ℝ => gaussPDF 0 v y) volume := by
  unfold gaussPDF
  have hfun : (fun y : ℝ => Real.exp (-(y - 0) ^ 2 / (2 * v))) =
      fun y : ℝ => Real.exp (-(1 / (2 * v)) * y ^ 2) := by
    funext y; congr 1; ring
  have hint : Integrable (fun y : ℝ => Real.exp (-(1 / (2 * v)) * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * v))
  rw [← hfun] at hint
  exact hint.const_mul _

private lemma integrable_mul_gaussPDF_zero {v : ℝ} (hv : 0 < v) :
    Integrable (fun y : ℝ => gaussPDF 0 v y * y) volume := by
  unfold gaussPDF
  have hfun : (fun y : ℝ => (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(y - 0) ^ 2 / (2 * v)) * y) =
      fun y : ℝ => (1 / Real.sqrt (2 * Real.pi * v)) * (y * Real.exp (-(1 / (2 * v)) * y ^ 2)) := by
    funext y
    have hexp : -(y - 0) ^ 2 / (2 * v) = -(1 / (2 * v)) * y ^ 2 := by ring
    rw [hexp]; ring
  rw [hfun]
  have hint : Integrable (fun y : ℝ => y ^ (1 : ℝ) * Real.exp (-(1 / (2 * v)) * y ^ 2)) volume :=
    integrable_rpow_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * v)) (by norm_num : (-1 : ℝ) < 1)
  have hint' : Integrable (fun y : ℝ => y * Real.exp (-(1 / (2 * v)) * y ^ 2)) volume := by
    simpa [Real.rpow_one] using hint
  exact hint'.const_mul _

private lemma integral_mul_gaussPDF_zero {v : ℝ} (hv : 0 < v) :
    ∫ y : ℝ, gaussPDF 0 v y * y = 0 := by
  have hneg : ∫ y : ℝ, gaussPDF 0 v (-y) * (-y) = ∫ y : ℝ, gaussPDF 0 v y * y :=
    integral_neg_eq_self (fun y : ℝ => gaussPDF 0 v y * y) volume
  have hodd : (fun y : ℝ => gaussPDF 0 v (-y) * (-y)) =
      fun y : ℝ => -(gaussPDF 0 v y * y) := by
    funext y
    unfold gaussPDF
    have hsq : (-y - 0) ^ 2 = (y - 0) ^ 2 := by ring
    rw [hsq]
    ring
  rw [hodd, integral_neg] at hneg
  linarith

end OMA.P_mo_440562

theorem OMA.solution : type_of% @OMA.S_mo_440562.main := by
  have hkl : ∀ (m₁ m₂ v : ℝ), 0 < v → gaussianKL m₁ m₂ v = (m₁ - m₂) ^ 2 / (2 * v) := by
    intro m₁ m₂ v hv
    have hvne : v ≠ 0 := ne_of_gt hv
    have hsqrt_ne : Real.sqrt (2 * Real.pi * v) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))
    have hlog : ∀ x : ℝ,
        Real.log (gaussPDF m₁ v x / gaussPDF m₂ v x) =
          ((m₁ - m₂) / v) * (x - m₁) + (m₁ - m₂) ^ 2 / (2 * v) := by
      intro x
      unfold gaussPDF
      have hdiv : ((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(x - m₁) ^ 2 / (2 * v))) /
          ((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(x - m₂) ^ 2 / (2 * v))) =
          Real.exp (-(x - m₁) ^ 2 / (2 * v) - (-(x - m₂) ^ 2 / (2 * v))) := by
        rw [mul_div_mul_left _ _ (one_div_ne_zero hsqrt_ne), Real.exp_sub]
      rw [hdiv, Real.log_exp]
      field_simp [hvne]
      ring
    unfold gaussianKL
    simp_rw [hlog]
    have hshift : ∫ x : ℝ, gaussPDF m₁ v x * (((m₁ - m₂) / v) * (x - m₁) + (m₁ - m₂) ^ 2 / (2 * v)) =
        ∫ y : ℝ, gaussPDF 0 v y * (((m₁ - m₂) / v) * y + (m₁ - m₂) ^ 2 / (2 * v)) := by
      have h1 := integral_add_right_eq_self (μ := volume)
        (fun x : ℝ => gaussPDF m₁ v x * (((m₁ - m₂) / v) * (x - m₁) + (m₁ - m₂) ^ 2 / (2 * v))) m₁
      rw [← h1]
      congr 1
      funext y
      unfold gaussPDF
      simp only [add_sub_cancel_right, sub_zero]
    rw [hshift]
    have hfun : (fun y : ℝ => gaussPDF 0 v y * (((m₁ - m₂) / v) * y + (m₁ - m₂) ^ 2 / (2 * v))) =
        fun y : ℝ => ((m₁ - m₂) / v) * (gaussPDF 0 v y * y) +
          ((m₁ - m₂) ^ 2 / (2 * v)) * gaussPDF 0 v y := by
      funext y; ring
    rw [hfun]
    have hi1 : Integrable (fun y : ℝ => ((m₁ - m₂) / v) * (gaussPDF 0 v y * y)) volume :=
      (OMA.P_mo_440562.integrable_mul_gaussPDF_zero hv).const_mul _
    have hi2 : Integrable (fun y : ℝ => ((m₁ - m₂) ^ 2 / (2 * v)) * gaussPDF 0 v y) volume :=
      (OMA.P_mo_440562.integrable_gaussPDF_zero hv).const_mul _
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      OMA.P_mo_440562.integral_mul_gaussPDF_zero hv, OMA.P_mo_440562.integral_gaussPDF_zero hv]
    ring
  refine ⟨hkl, ?_⟩
  intro N x b₁ b₂ σ dt hdt hσ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hσk : σ k ≠ 0 := hσ k
  have hv : 0 < (σ k) ^ 2 * dt := mul_pos (sq_pos_of_ne_zero hσk) hdt
  rw [hkl _ _ _ hv]
  field_simp [hσk, ne_of_gt hdt]
  ring
