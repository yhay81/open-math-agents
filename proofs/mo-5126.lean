import OMAStatements.S_mo_5126

open scoped TensorProduct
open OMA.S_mo_5126 Metric

theorem OMA.solution : type_of% @OMA.S_mo_5126.main := by
  refine ⟨?_, ?_⟩
  · intro R _ V W _ _ _ _ A R_A B R_B w hA hB
    apply TensorProduct.ext'
    intro v u
    have hAv : A (R_A v) - w • R_A v = v := by
      have h := LinearMap.congr_fun hA v
      simpa [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply] using h
    have hBu : B (R_B u) + w • R_B u = u := by
      have h := LinearMap.congr_fun hB u
      simpa [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply] using h
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    have h1 : A (R_A v) = v + w • R_A v := eq_add_of_sub_eq hAv
    have h2 : B (R_B u) = u - w • R_B u := eq_sub_of_add_eq hBu
    rw [h1, h2, TensorProduct.add_tmul, TensorProduct.tmul_sub, TensorProduct.smul_tmul]
    abel
  · intro a b c R ha hb
    have hdiff : DifferentiableOn ℂ (fun w : ℂ => (w + b)⁻¹) (closedBall c R) := by
      intro w hw
      have hne : w + b ≠ 0 := by
        intro h0
        have hw_eq : w = -b := eq_neg_of_add_eq_zero_left h0
        have hle : ‖w - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hw
        rw [hw_eq] at hle
        exact not_lt_of_ge hle hb
      exact ((differentiableAt_id.add (differentiableAt_const b)).inv hne).differentiableWithinAt
    have hdc : DiffContOnCl ℂ (fun w : ℂ => (w + b)⁻¹) (ball c R) :=
      ⟨hdiff.mono ball_subset_closedBall,
        hdiff.continuousOn.mono closure_ball_subset_closedBall⟩
    have ha_mem : a ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using ha
    simpa [smul_eq_mul] using hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul ha_mem
