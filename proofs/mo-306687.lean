import OMAStatements.S_mo_306687
import Mathlib

open OMA.S_mo_306687 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_306687.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n L ε hε
    dsimp only
    have hdet : (Matrix.fromBlocks L (0 : Matrix (Fin n) (Fin 1) ℤ) (0 : Matrix (Fin 1) (Fin n) ℤ)
        (Matrix.of fun _ _ => ε)).det = L.det * ε := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]
      rfl
    refine ⟨?_, fun hsym => ?_⟩
    · rw [hdet, abs_mul]
      rcases hε with rfl | rfl <;> simp
    · apply Matrix.ext; intro i j
      cases i <;> cases j
      · simpa [Matrix.fromBlocks] using congrFun (congrFun hsym.eq _) _
      · simp [Matrix.fromBlocks]
      · simp [Matrix.fromBlocks]
      · simp [Matrix.fromBlocks]
  · intro n L P hP
    refine ⟨fun hsym => ?_, ?_, fun heven v => ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hsym.eq, Matrix.mul_assoc]
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      rcases hP with h | h <;> rw [h] <;> ring
    · have hq : dotProduct v ((Pᵀ * L * P).mulVec v) =
          dotProduct (P.mulVec v) (L.mulVec (P.mulVec v)) := by
        calc dotProduct v ((Pᵀ * L * P).mulVec v)
            = dotProduct v (Pᵀ.mulVec ((L * P).mulVec v)) := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = dotProduct (v ᵥ* Pᵀ) ((L * P).mulVec v) := Matrix.dotProduct_mulVec v Pᵀ _
          _ = dotProduct (P.mulVec v) (L.mulVec (P.mulVec v)) := by
              rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      rw [hq]
      exact heven (P.mulVec v)
  · intro n L ε hε
    rcases hε with rfl | rfl <;> omega
  · intro a ε hε
    dsimp only
    refine ⟨by simp [Matrix.det_fin_two], ?_⟩
    apply Matrix.ext; intro i j
    have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
      (rcases hε with rfl | rfl <;> ring)
