import OMAStatements.S_mo_199109

open OMA.S_mo_199109

theorem OMA.solution : type_of% @OMA.S_mo_199109.main := by
  intro N x
  have hdet : Matrix.det (Matrix.vandermonde x) =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) := Matrix.det_vandermonde x
  refine ⟨hdet, sq_nonneg _, ?_, ?_⟩
  · rw [sq_pos_iff, hdet]
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, Finset.mem_Ioi, true_implies,
      sub_ne_zero]
    constructor
    · intro h i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (h i j hlt hij.symm).elim
      · rfl
      · exact (h j i hgt hij).elim
    · intro hinj i j hlt heq
      exact (ne_of_gt hlt) (hinj heq)
  · intro σ
    have hsub : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := by
      ext i j
      simp [Matrix.vandermonde]
    rw [hsub, Matrix.det_permute, mul_pow]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
