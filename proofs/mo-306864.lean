import OMAStatements.S_mo_306864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_306864.main := by
  constructor
  · intro g M hskew hdet
    refine ⟨?_, ?_, ?_⟩
    · intro P
      constructor
      · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hskew]
        simp [Matrix.mul_assoc]
      · have hPdet : |P.val.det| = 1 := by
          have h1 : P.val.det * P.inv.det = 1 := by
            rw [← Matrix.det_mul, P.val_inv, Matrix.det_one]
          exact Int.isUnit_iff_abs_eq.mp (isUnit_iff_exists_inv.mpr ⟨P.inv.det, h1⟩)
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, abs_mul, abs_mul, hPdet, hdet]
        norm_num
    · simp
    · intro P Q hP hQ
      calc (P * Q).transpose * M * (P * Q)
          = Q.transpose * (P.transpose * M * P) * Q := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
        _ = Q.transpose * M * Q := by rw [hP]
        _ = M := hQ
  · intro n H f hpos hf
    have hdiag : ∀ j : Fin n, (f.transpose * H * f) j j =
        dotProduct (fun i ↦ f i j) (H.mulVec (fun i ↦ f i j)) := by
      intro j
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    have hnonneg : ∀ j : Fin n, 0 ≤ (f.transpose * H * f) j j := by
      intro j
      rw [hdiag j]
      by_cases hv : (fun i ↦ f i j) = 0
      · simp [hv]
      · exact (hpos _ hv).le
    have hex : ∃ j : Fin n, (fun i ↦ f i j) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hf
      ext i j
      exact congrFun (hall j) i
    obtain ⟨j0, hj0⟩ := hex
    have hlt0 : 0 < (f.transpose * H * f) j0 j0 := by rw [hdiag j0]; exact hpos _ hj0
    change 0 < ∑ j : Fin n, (f.transpose * H * f) j j
    calc (0 : ℝ) < (f.transpose * H * f) j0 j0 := hlt0
      _ ≤ ∑ j : Fin n, (f.transpose * H * f) j j :=
          Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ j0)
