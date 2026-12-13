import OMAStatements.S_mo_346796
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

open scoped InnerProductSpace Real
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_346796.main := by
  intro α t hα ht K j
  have h2α : (2 * α) ≠ 0 := by positivity
  set r : ℝ := t ^ (2 * α)⁻¹ with hr_def
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht _
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hrinv_eq : r⁻¹ = t ^ (-(2 * α)⁻¹) := by
    rw [hr_def, Real.rpow_neg ht.le]
  have hr_pow : r ^ (2 * α) = t := by
    rw [hr_def, ← Real.rpow_mul ht.le, inv_mul_cancel₀ h2α, Real.rpow_one]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
    simp [finrank_euclideanSpace]
  have hK_scale : ∀ x : EuclideanSpace ℝ (Fin 3),
      K t j x = ((t ^ (-(2 * α)⁻¹) : ℝ) : ℂ) ^ 4 * K 1 j (t ^ (-(2 * α)⁻¹) • x) := by
    intro x
    rw [← hrinv_eq]
    dsimp only [K]
    let f : EuclideanSpace ℝ (Fin 3) → ℂ := fun ξ =>
      Complex.I * (ξ j : ℂ) *
        Complex.exp (-((t * ‖ξ‖ ^ (2 * α) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))
    have hchg : (∫ η : EuclideanSpace ℝ (Fin 3), f (r⁻¹ • η)) =
        (r ^ 3) • ∫ ξ : EuclideanSpace ℝ (Fin 3), f ξ := by
      have h := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) f hr_pos.le
      rw [hfin] at h
      exact h
    have hf_eval : ∀ η : EuclideanSpace ℝ (Fin 3),
        f (r⁻¹ • η) =
          (r⁻¹ : ℂ) *
            (Complex.I * (η j : ℂ) *
              Complex.exp (-((1 * ‖η‖ ^ (2 * α) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (⟪η, r⁻¹ • x⟫_ℝ : ℂ))) := by
      intro η
      dsimp only [f]
      have hnorm : ‖r⁻¹ • η‖ = r⁻¹ * ‖η‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      have hexp : t * ‖r⁻¹ • η‖ ^ (2 * α) = 1 * ‖η‖ ^ (2 * α) := by
        rw [hnorm, Real.mul_rpow (inv_pos.mpr hr_pos).le (norm_nonneg η),
          Real.inv_rpow hr_pos.le, hr_pow, ← mul_assoc, mul_inv_cancel₀ ht.ne']
      have hinner : ⟪r⁻¹ • η, x⟫_ℝ = ⟪η, r⁻¹ • x⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right]
      have hcoord : (r⁻¹ • η) j = r⁻¹ * η j := rfl
      rw [hexp, hinner, hcoord]
      push_cast
      ring
    have hint_eq : (∫ ξ : EuclideanSpace ℝ (Fin 3), f ξ) =
        ((r⁻¹ : ℝ) : ℂ) ^ 4 *
          ∫ η : EuclideanSpace ℝ (Fin 3),
            Complex.I * (η j : ℂ) *
              Complex.exp (-((1 * ‖η‖ ^ (2 * α) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (⟪η, r⁻¹ • x⟫_ℝ : ℂ)) := by
      have h1 : (∫ η : EuclideanSpace ℝ (Fin 3), f (r⁻¹ • η)) =
          (r⁻¹ : ℂ) *
            ∫ η : EuclideanSpace ℝ (Fin 3),
              Complex.I * (η j : ℂ) *
                Complex.exp (-((1 * ‖η‖ ^ (2 * α) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (⟪η, r⁻¹ • x⟫_ℝ : ℂ)) := by
        simp_rw [hf_eval]
        rw [MeasureTheory.integral_const_mul]
      have h2 : (∫ ξ : EuclideanSpace ℝ (Fin 3), f ξ) =
          ((r ^ 3)⁻¹ : ℝ) • ∫ η : EuclideanSpace ℝ (Fin 3), f (r⁻¹ • η) := by
        rw [hchg, smul_smul, inv_mul_cancel₀ (pow_ne_zero 3 hr_ne), one_smul]
      rw [h2, h1, Complex.real_smul]
      push_cast
      ring
    rw [hint_eq]
    ring
  have hnorm_pt : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖K t j x‖ = (r⁻¹) ^ 4 * ‖K 1 j (r⁻¹ • x)‖ := by
    intro x
    rw [hK_scale x, ← hrinv_eq, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
  have hL1_scale : (∫ x : EuclideanSpace ℝ (Fin 3), ‖K t j x‖) =
      t ^ (-(2 * α)⁻¹) * ∫ y : EuclideanSpace ℝ (Fin 3), ‖K 1 j y‖ := by
    simp_rw [hnorm_pt]
    rw [MeasureTheory.integral_const_mul]
    have hchg := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (fun y => ‖K 1 j y‖) hr_pos.le
    rw [hfin, smul_eq_mul] at hchg
    rw [hchg, ← hrinv_eq]
    field_simp [hr_ne]
  refine ⟨hK_scale, hL1_scale, ?_⟩
  intro φ M hM hφ hK1_int x hint
  have hneg_inv : (volume : Measure (EuclideanSpace ℝ (Fin 3))).IsNegInvariant := by
    refine ⟨?_⟩
    have hmap := MeasureTheory.Measure.map_addHaar_smul
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) (by norm_num : (-1 : ℝ) ≠ 0)
    have hfn : (fun y : EuclideanSpace ℝ (Fin 3) => (-1 : ℝ) • y) = Neg.neg := by
      funext y
      simp
    rw [hfn, hfin] at hmap
    simpa [Measure.neg] using hmap
  have hKt_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => ‖K t j y‖) := by
    have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => ‖K 1 j (r⁻¹ • y)‖) :=
      hK1_int.comp_smul (inv_ne_zero hr_ne)
    have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => (r⁻¹) ^ 4 * ‖K 1 j (r⁻¹ • y)‖) :=
      h1.const_mul _
    exact h2.congr (Filter.Eventually.of_forall fun y => (hnorm_pt y).symm)
  have hKt_shift_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => ‖K t j (x - y)‖ * M) :=
    (hKt_int.comp_sub_left x).mul_const M
  calc
    ‖∫ y : EuclideanSpace ℝ (Fin 3), K t j (x - y) * φ y‖
        ≤ ∫ y : EuclideanSpace ℝ (Fin 3), ‖K t j (x - y) * φ y‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ y : EuclideanSpace ℝ (Fin 3), ‖K t j (x - y)‖ * M := by
          refine integral_mono hint.norm hKt_shift_int (fun y => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hφ y) (norm_nonneg _)
    _ = (∫ y : EuclideanSpace ℝ (Fin 3), ‖K t j (x - y)‖) * M :=
          integral_mul_const M _
    _ = (∫ z : EuclideanSpace ℝ (Fin 3), ‖K t j z‖) * M := by
          rw [MeasureTheory.integral_sub_left_eq_self (fun z => ‖K t j z‖) volume x]
    _ = t ^ (-(2 * α)⁻¹) * (∫ z : EuclideanSpace ℝ (Fin 3), ‖K 1 j z‖) * M := by
          rw [hL1_scale]
