import OMAStatements.S_mo_392803
import Mathlib.Analysis.Calculus.ContDiff.Operations

open OMA.S_mo_392803

theorem OMA.solution : type_of% @OMA.S_mo_392803.main := by
  intro a b μ D p φ hμ hD hp hφ hφa hφb hdφa hdφb
  have hμp : ContDiff ℝ 2 (fun y => μ y * p y) := hμ.mul hp
  have hDp : ContDiff ℝ 2 (fun y => D y * p y) := hD.mul hp
  have hdμp : ContDiff ℝ 1 (deriv (fun y => μ y * p y)) := ContDiff.deriv' hμp
  have hdDp : ContDiff ℝ 1 (deriv (fun y => D y * p y)) := ContDiff.deriv' hDp
  have hddDp : ContDiff ℝ 0 (deriv (deriv (fun y => D y * p y))) := ContDiff.deriv' hdDp
  have hdφ : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' hφ
  have hddφ : ContDiff ℝ 0 (deriv (deriv φ)) := ContDiff.deriv' hdφ
  have h_drift :
      (∫ x in a..b, (μ x * p x) * deriv φ x) =
        -∫ x in a..b, deriv (fun y => μ y * p y) x * φ x := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := b)
      (u := fun y => μ y * p y) (u' := deriv (fun y => μ y * p y))
      (v := φ) (v' := deriv φ)
      (fun x _ => (hμp.differentiable (by norm_num) x).hasDerivAt)
      (fun x _ => (hφ.differentiable (by norm_num) x).hasDerivAt)
      (hdμp.continuous.intervalIntegrable a b)
      (hdφ.continuous.intervalIntegrable a b)
    rw [hφa, hφb] at hibp
    linarith
  have h_diff1 :
      (∫ x in a..b, (D x * p x) * deriv (deriv φ) x) =
        -∫ x in a..b, deriv (fun y => D y * p y) x * deriv φ x := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := b)
      (u := fun y => D y * p y) (u' := deriv (fun y => D y * p y))
      (v := deriv φ) (v' := deriv (deriv φ))
      (fun x _ => (hDp.differentiable (by norm_num) x).hasDerivAt)
      (fun x _ => (hdφ.differentiable (by norm_num) x).hasDerivAt)
      (hdDp.continuous.intervalIntegrable a b)
      (hddφ.continuous.intervalIntegrable a b)
    rw [hdφa, hdφb] at hibp
    linarith
  have h_diff2 :
      (∫ x in a..b, deriv (fun y => D y * p y) x * deriv φ x) =
        -∫ x in a..b, deriv (deriv (fun y => D y * p y)) x * φ x := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := b)
      (u := deriv (fun y => D y * p y)) (u' := deriv (deriv (fun y => D y * p y)))
      (v := φ) (v' := deriv φ)
      (fun x _ => (hdDp.differentiable (by norm_num) x).hasDerivAt)
      (fun x _ => (hφ.differentiable (by norm_num) x).hasDerivAt)
      (hddDp.continuous.intervalIntegrable a b)
      (hdφ.continuous.intervalIntegrable a b)
    rw [hφa, hφb] at hibp
    linarith
  have h_diff :
      (∫ x in a..b, (D x * p x) * deriv (deriv φ) x) =
        ∫ x in a..b, deriv (deriv (fun y => D y * p y)) x * φ x := by
    linarith
  have h_int1 : IntervalIntegrable (fun x => (μ x * p x) * deriv φ x) MeasureTheory.volume a b :=
    (hμp.continuous.mul hdφ.continuous).intervalIntegrable a b
  have h_int2 : IntervalIntegrable (fun x => (D x * p x) * deriv (deriv φ) x)
      MeasureTheory.volume a b :=
    (hDp.continuous.mul hddφ.continuous).intervalIntegrable a b
  have h_int3 : IntervalIntegrable (fun x => -(deriv (fun y => μ y * p y) x * φ x))
      MeasureTheory.volume a b :=
    (hdμp.continuous.mul hφ.continuous).neg.intervalIntegrable a b
  have h_int4 : IntervalIntegrable (fun x => deriv (deriv (fun y => D y * p y)) x * φ x)
      MeasureTheory.volume a b :=
    (hddDp.continuous.mul hφ.continuous).intervalIntegrable a b
  have h_adj :
      (∫ x in a..b, (μ x * deriv φ x + D x * deriv (deriv φ) x) * p x) =
        ∫ x in a..b, φ x * (-deriv (fun y => μ y * p y) x +
          deriv (deriv (fun y => D y * p y)) x) := by
    have hlhs : (fun x => (μ x * deriv φ x + D x * deriv (deriv φ) x) * p x) =
        (fun x => (μ x * p x) * deriv φ x + (D x * p x) * deriv (deriv φ) x) := by
      ext x; ring
    have hrhs : (fun x => φ x * (-deriv (fun y => μ y * p y) x +
          deriv (deriv (fun y => D y * p y)) x)) =
        (fun x => -(deriv (fun y => μ y * p y) x * φ x) +
          deriv (deriv (fun y => D y * p y)) x * φ x) := by
      ext x; ring
    rw [hlhs, hrhs, intervalIntegral.integral_add h_int1 h_int2,
      intervalIntegral.integral_add h_int3 h_int4, intervalIntegral.integral_neg, h_drift, h_diff]
  refine ⟨h_adj, ?_⟩
  intro p_t hpt heq
  have h_int_pt : IntervalIntegrable (fun x => φ x * p_t x) MeasureTheory.volume a b :=
    (hφ.continuous.mul hpt).intervalIntegrable a b
  have h_int_rhs : IntervalIntegrable
      (fun x => φ x * (-deriv (fun y => μ y * p y) x +
        deriv (deriv (fun y => D y * p y)) x)) MeasureTheory.volume a b :=
    (hφ.continuous.mul (hdμp.continuous.neg.add hddDp.continuous)).intervalIntegrable a b
  have hsub : (fun x => φ x * (p_t x + deriv (fun y => μ y * p y) x -
        deriv (deriv (fun y => D y * p y)) x)) =
      (fun x => φ x * p_t x - φ x * (-deriv (fun y => μ y * p y) x +
        deriv (deriv (fun y => D y * p y)) x)) := by
    ext x; ring
  rw [hsub, intervalIntegral.integral_sub h_int_pt h_int_rhs, heq, h_adj, sub_self]
