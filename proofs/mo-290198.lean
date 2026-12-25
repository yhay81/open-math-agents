import OMAStatements.S_mo_290198
import Mathlib

namespace OMA.P_mo_290198

open OMA.S_mo_290198

end OMA.P_mo_290198

open OMA.P_mo_290198 OMA.S_mo_290198 in
theorem OMA.solution : type_of% @OMA.S_mo_290198.main := by
  intro t m n X Y Z _ _ _ C₁ C₂ f g
  refine ⟨?_, ?_, ?_⟩
  · intro ht
    have hdisc : 0 ≤ t ^ 2 - 4 := by nlinarith
    have hsq : Real.sqrt (t ^ 2 - 4) ^ 2 = t ^ 2 - 4 := Real.sq_sqrt hdisc
    have hspos : 0 < Real.sqrt (t ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
    have hslt : Real.sqrt (t ^ 2 - 4) < t := by nlinarith
    have hlp_gt : 1 < (t + Real.sqrt (t ^ 2 - 4)) / 2 := by linarith
    have hlp_pos : 0 < (t + Real.sqrt (t ^ 2 - 4)) / 2 := by linarith
    have hlm_pos : 0 < (t - Real.sqrt (t ^ 2 - 4)) / 2 := by linarith
    have hprod : (t + Real.sqrt (t ^ 2 - 4)) / 2 * ((t - Real.sqrt (t ^ 2 - 4)) / 2) = 1 := by
      nlinarith
    have hlm_lt : (t - Real.sqrt (t ^ 2 - 4)) / 2 < 1 := by nlinarith
    have hlm_eq : (t - Real.sqrt (t ^ 2 - 4)) / 2 = ((t + Real.sqrt (t ^ 2 - 4)) / 2)⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod
    refine ⟨by ring, hprod, hlp_gt, hlm_pos, hlm_lt,
      zpow_add₀ (ne_of_gt hlp_pos) m n,
      by rw [hlm_eq, inv_zpow],
      fun hmn => zpow_lt_zpow_right₀ hlp_gt hmn⟩
  · have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h00 : catMat 0 0 = 2 := rfl
    have h01 : catMat 0 1 = 1 := rfl
    have h10 : catMat 1 0 = 1 := rfl
    have h11 : catMat 1 1 = 1 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two, h00, h01, h10, h11]; norm_num
    · rw [Matrix.trace, Fin.sum_univ_two]
      simp only [Matrix.diag_apply, h00, h11]; norm_num
    · funext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01]
        ring_nf
        rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 * Real.sqrt 5 ^ 2 by ring, h5]; ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, h10, h11]
        ring_nf; rw [h5]; ring
    · funext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01]
        ring_nf
        rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 * Real.sqrt 5 ^ 2 by ring, h5]; ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, h10, h11]
        ring_nf; rw [h5]; ring
  · refine ⟨⟨le_refl 1, fun x y => by simp⟩, fun ⟨h1, hf⟩ ⟨h2, hg⟩ => ?_⟩
    have h1p : 0 < C₁ := by linarith
    have h2p : 0 < C₂ := by linarith
    refine ⟨by nlinarith, fun x y => ⟨?_, ?_⟩⟩
    · calc (C₁ * C₂)⁻¹ * dist x y
          = C₂⁻¹ * (C₁⁻¹ * dist x y) := by rw [mul_inv_rev]; ring
        _ ≤ C₂⁻¹ * dist (f x) (f y) := mul_le_mul_of_nonneg_left (hf x y).1 (by positivity)
        _ ≤ dist (g (f x)) (g (f y)) := (hg (f x) (f y)).1
    · calc dist (g (f x)) (g (f y))
          ≤ C₂ * dist (f x) (f y) := (hg (f x) (f y)).2
        _ ≤ C₂ * (C₁ * dist x y) := mul_le_mul_of_nonneg_left (hf x y).2 (by positivity)
        _ = (C₁ * C₂) * dist x y := by ring
