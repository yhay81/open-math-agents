import OMAStatements.S_mo_328708

theorem OMA.solution : type_of% @OMA.S_mo_328708.main := by
  intro H _ _ D hsymm
  have hpyth : ∀ x : H, ‖D x + Complex.I • x‖ ^ 2 = ‖D x‖ ^ 2 + ‖x‖ ^ 2 := by
    intro x
    have him : (inner ℂ (D x) x).im = 0 := by
      have hconj : starRingEnd ℂ (inner ℂ (D x) x) = inner ℂ (D x) x := by
        rw [inner_conj_symm, hsymm x x]
      have h1 := congrArg Complex.im hconj
      simp only [Complex.conj_im] at h1
      linarith
    have hre : (inner ℂ (D x) (Complex.I • x)).re = 0 := by
      rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, him]
      ring
    have hnorm := norm_add_sq (𝕜 := ℂ) (D x) (Complex.I • x)
    rw [norm_smul, Complex.norm_I, one_mul, RCLike.re_to_complex, hre] at hnorm
    linarith
  have hle : ∀ x : H, ‖x‖ ≤ ‖D x + Complex.I • x‖ := by
    intro x
    have hsq : ‖x‖ ^ 2 ≤ ‖D x + Complex.I • x‖ ^ 2 := by
      rw [hpyth x]
      linarith [sq_nonneg ‖D x‖]
    nlinarith [norm_nonneg x, norm_nonneg (D x + Complex.I • x)]
  refine ⟨hpyth, hle, ?_⟩
  intro x y hxy
  have hsub : D (x - y) + Complex.I • (x - y) = 0 := by
    rw [map_sub, smul_sub]
    have : (D x + Complex.I • x) - (D y + Complex.I • y) = 0 := sub_eq_zero.mpr hxy
    simpa only [add_sub_add_comm] using this
  have hnorm0 : ‖x - y‖ ≤ 0 := by
    have := hle (x - y)
    rwa [hsub, norm_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
