import OMAStatements.S_mo_222747
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222747.main := by
  intro m A γ B c φ hA
  congr 1
  have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hdot : dotProduct (Matrix.mulVec (Matrix.transpose A⁻¹) γ) (Matrix.mulVec A B) =
      dotProduct γ B := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_transpose,
      show Matrix.vecMul (Matrix.mulVec (Matrix.transpose A⁻¹) γ) A =
        Matrix.vecMul γ (A⁻¹ * A) by
          rw [Matrix.mulVec_transpose, Matrix.vecMul_vecMul],
      hmul, Matrix.vecMul_one]
  rw [dotProduct_add, hdot]
  ring
