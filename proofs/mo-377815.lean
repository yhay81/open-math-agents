import OMAStatements.S_mo_377815
import Mathlib

namespace OMA.P_mo_377815

open OMA.S_mo_377815

lemma mobius_diff (A : Matrix (Fin 2) (Fin 2) ℂ) {z w : ℂ}
    (hz : mobDenom A z ≠ 0) (hw : mobDenom A w ≠ 0) :
    mobius A z - mobius A w = A.det * (z - w) / (mobDenom A z * mobDenom A w) := by
  unfold mobius
  unfold mobDenom at hz hw ⊢
  rw [div_sub_div _ _ hz hw, Matrix.det_fin_two]
  congr 1; ring

end OMA.P_mo_377815

open OMA.P_mo_377815 OMA.S_mo_377815 in
theorem OMA.solution : type_of% @OMA.S_mo_377815.main := by
  intro A B c z z₁ z₂ z₃ z₄ k g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hc
    unfold mobius mobDenom
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show c * A 0 0 * z + c * A 0 1 = c * (A 0 0 * z + A 0 1) by ring,
      show c * A 1 0 * z + c * A 1 1 = c * (A 1 0 * z + A 1 1) by ring,
      mul_div_mul_left _ _ hc]
  · simp [mobius, mobDenom]
  · intro hB hA
    unfold mobius
    unfold mobDenom at hB hA ⊢
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have hAB : (A 1 0 * B 0 0 + A 1 1 * B 1 0) * z + (A 1 0 * B 0 1 + A 1 1 * B 1 1) =
        (A 1 0 * ((B 0 0 * z + B 0 1) / (B 1 0 * z + B 1 1)) + A 1 1) * (B 1 0 * z + B 1 1) := by
      field_simp [hB]; ring
    have hnum : (A 0 0 * B 0 0 + A 0 1 * B 1 0) * z + (A 0 0 * B 0 1 + A 0 1 * B 1 1) =
        (A 0 0 * ((B 0 0 * z + B 0 1) / (B 1 0 * z + B 1 1)) + A 0 1) * (B 1 0 * z + B 1 1) := by
      field_simp [hB]; ring
    rw [hnum, hAB, mul_div_mul_right _ _ hB]
  · intro hdet h1 h2 h3 h4 h14 h23
    unfold crossRatio
    rw [mobius_diff A h1 h3, mobius_diff A h2 h4, mobius_diff A h1 h4, mobius_diff A h2 h3]
    have hd14 : z₁ - z₄ ≠ 0 := sub_ne_zero.mpr h14
    have hd23 : z₂ - z₃ ≠ 0 := sub_ne_zero.mpr h23
    field_simp [hdet, h1, h2, h3, h4, hd14, hd23]
  · intro hg
    refine ⟨?_, ?_, fun i => by have := hg i; omega⟩
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by have := hg i; omega
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hg i; omega
