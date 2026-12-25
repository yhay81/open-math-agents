import OMAStatements.S_mo_311595
import Mathlib

open OMA.S_mo_311595 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_311595.main := by
  have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt2 : Real.sqrt 3 < 2 := by
    calc Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have hden : Real.sqrt 3 + 2 ≠ 0 := by linarith
  have hX11 : -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) = (2 - Real.sqrt 3) ^ 2 / 2 := by
    field_simp [hden]
    nlinarith [hs_sq]
  have hX11_nn : 0 ≤ -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) := by
    rw [hX11]; positivity
  have hX11_le : -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) ≤ 1 / 2 := by
    rw [hX11]; nlinarith [hs_pos, hs_lt2]
  have htrA : A.trace = -1 := by
    simp [A, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hA00 : A 0 0 = -1 := rfl
  have hA01 : A 0 1 = (Real.sqrt 3 + 2) / 2 := rfl
  have hA10 : A 1 0 = (Real.sqrt 3 - 2) / 2 := rfl
  have hA11 : A 1 1 = 0 := rfl
  have hchar : A.charpoly = (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, RingHom.mapMatrix_apply,
      Matrix.map_apply, hA00, hA01, hA10, hA11, sub_zero, zero_sub]
    rw [neg_mul_neg, ← map_mul,
      show ((Real.sqrt 3 + 2) / 2) * ((Real.sqrt 3 - 2) / 2) = -(1 / 4 : ℝ) by nlinarith [hs_sq]]
    have hrhs : (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 =
        Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (1 / 4 : ℝ) := by
      have h1 : Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.X * Polynomial.C (1 / 2 : ℝ) =
          Polynomial.X := by
        rw [mul_comm Polynomial.X, ← add_mul, ← map_add]
        norm_num
      have h2 : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ) = Polynomial.C (1 / 4 : ℝ) := by
        rw [← map_mul]; norm_num
      calc (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2
          = Polynomial.X ^ 2 + (Polynomial.C (1 / 2 : ℝ) * Polynomial.X +
              Polynomial.X * Polynomial.C (1 / 2 : ℝ)) +
              Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ) := by ring
        _ = Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (1 / 4 : ℝ) := by rw [h1, h2]
    rw [hrhs]
    simp only [map_neg, map_zero, map_one]
    ring
  have hX_psd : X.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [X]
    · intro v
      simp only [star_trivial, Matrix.mulVec, dotProduct, X, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, mul_zero, add_zero, zero_add]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), hX11_nn]
  have hlyap_eq : -(A * X + X * A.transpose) = !![1, 0; 0, 0] := by
    have hA00 : A 0 0 = -1 := rfl
    have hA01 : A 0 1 = (Real.sqrt 3 + 2) / 2 := rfl
    have hA10 : A 1 0 = (Real.sqrt 3 - 2) / 2 := rfl
    have hA11 : A 1 1 = 0 := rfl
    have hX00 : X 0 0 = 1 / 2 := rfl
    have hX01 : X 0 1 = 0 := rfl
    have hX10 : X 1 0 = 0 := rfl
    have hX11 : X 1 1 = -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) := rfl
    have hE00 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
    have hE01 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
    have hE10 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
    have hE11 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        hA00, hA01, hA10, hA11, hX00, hX01, hX10, hX11, hE00, hE01, hE10, hE11]
    · norm_num
    · field_simp [hden]; ring
    · field_simp [hden]; ring
    · ring
  have hlyap_psd : (-(A * X + X * A.transpose)).PosSemidef := by
    rw [hlyap_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · intro v
      simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, mul_zero, add_zero, zero_add,
        one_mul]
      exact mul_self_nonneg (v 0)
  have hdiff_psd : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [X]
    · intro v
      simp only [star_trivial, Matrix.mulVec, dotProduct, X, Fin.sum_univ_two, Fin.isValue,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one,
        one_ne_zero, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, sub_self, zero_mul,
        mul_zero, add_zero, zero_add]
      nlinarith [sq_nonneg (v 1), hX11_le]
  have htrAX : (A * X).trace = -1 / 2 := by
    simp [A, X, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  exact ⟨htrA, hchar, hX_psd, hlyap_psd, hdiff_psd, htrAX⟩
