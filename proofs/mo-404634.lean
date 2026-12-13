import OMAStatements.S_mo_404634
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

theorem OMA.solution : type_of% @OMA.S_mo_404634.main := by
  intro n hn
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  refine ⟨?_, ?_⟩
  · intro Q v hQ
    have hdot : dotProduct (Q.mulVec v) (Q.mulVec v) = dotProduct v v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
        Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  · intro v hv
    let e0 : Fin n := ⟨0, h0⟩
    let e1 : Fin n := ⟨1, h1⟩
    have he01 : e0 ≠ e1 := by
      intro heq
      have := congrArg Fin.val heq
      simp [e0, e1] at this
    let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hvE_norm : ‖vE‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      have hsum : ∑ i : Fin n, ‖vE i‖ ^ 2 = 1 := by
        simpa [vE, Real.norm_eq_abs, sq_abs] using hv
      rw [hsum, Real.sqrt_one]
    have hortho : Orthonormal ℝ (({e0} : Set (Fin n)).domRestrict (fun _ : Fin n => vE)) := by
      refine ⟨?_, ?_⟩
      · intro i
        exact hvE_norm
      · intro i j hij
        exfalso
        apply hij
        apply Subtype.ext
        have hi : i.1 = e0 := i.2
        have hj : j.1 = e0 := j.2
        exact hi.trans hj.symm
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb0 : b e0 = vE := hb e0 rfl
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => b j i
    have hQ_orth : Q.transpose * Q = 1 := by
      ext j k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
      have hinner : ∑ i : Fin n, b j i * b k i = @inner ℝ _ _ (b k) (b j) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_comm]
      rw [hinner, orthonormal_iff_ite.mp b.orthonormal k j]
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk, Ne.symm hjk]
    have hQ_col0 : Q.mulVec (Pi.single e0 1) = v := by
      funext i
      rw [Matrix.mulVec_single]
      have := congrArg (fun u : EuclideanSpace ℝ (Fin n) => u i) hb0
      simpa [Q, Matrix.col, vE] using this
    have hQ_det_sq : Q.det * Q.det = 1 := by
      have h := congrArg Matrix.det hQ_orth
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have hQ_det : Q.det = 1 ∨ Q.det = -1 := by
      have hfac : (Q.det - 1) * (Q.det + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · left; linarith
      · right; linarith
    rcases hQ_det with hpos | hneg
    · exact ⟨Q, hQ_orth, hpos, hQ_col0⟩
    · let d : Fin n → ℝ := fun j => if j = e1 then -1 else 1
      let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
      refine ⟨Q * D, ?_, ?_, ?_⟩
      · have hDD : D * D = 1 := by
          ext i j
          simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, d]
          by_cases hij : i = j
          · subst hij; split_ifs <;> norm_num
          · simp [hij]
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
          ← Matrix.mul_assoc Q.transpose Q D, hQ_orth, Matrix.one_mul, hDD]
      · rw [Matrix.det_mul, hneg, Matrix.det_diagonal]
        have hprod : ∏ j : Fin n, d j = -1 := by
          rw [Finset.prod_eq_single e1]
          · simp [d]
          · intro j _ hj
            simp [d, hj]
          · intro hmem
            exact absurd (Finset.mem_univ e1) hmem
        rw [hprod]
        norm_num
      · rw [← Matrix.mulVec_mulVec]
        have hDe0 : D.mulVec (Pi.single e0 1) = Pi.single e0 1 := by
          funext i
          rw [Matrix.mulVec_diagonal]
          by_cases hi : i = e0
          · subst hi; simp [d, he01]
          · simp [Pi.single_eq_of_ne hi]
        rw [hDe0, hQ_col0]
