import OMAStatements.S_mo_482314

theorem OMA.solution : type_of% @OMA.S_mo_482314.main := by
  intro d e L a b M N
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_add_distrib, mul_add, add_mul]
    congr 1
    congr 1; ext k; congr 1; ext l; ring
  · intro hM
    ext i j
    have hij := congrArg (fun X : Matrix (Fin e) (Fin e) ℝ => X i j) (by
      calc L * M * L.transpose + (L * M * L.transpose).transpose
          = L * (M + M.transpose) * L.transpose := by
            simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = L * Matrix.vecMulVec a a * L.transpose := by rw [hM]
        _ = Matrix.vecMulVec (L.mulVec a) (L.mulVec a) := by
            ext u v
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
              Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
            congr 1; ext k; congr 1; ext l; ring)
    exact hij
  · intro hM hN
    ext i j
    have h1 := congrFun (congrFun hM i) j
    have h2 := congrFun (congrFun hN i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Pi.add_apply] at h1 h2 ⊢
    linarith
