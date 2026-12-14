import OMAStatements.S_mo_199789

open OMA.S_mo_199789

theorem OMA.solution : type_of% @OMA.S_mo_199789.main := by
  intro n hn
  have hp1_ne : firstPontryagin n ≠ 0 := by
    intro h0
    have hev := congr_arg (MvPolynomial.eval (fun i : Fin n => if i = ⟨0, hn⟩ then (1 : ℝ) else 0)) h0
    simp only [firstPontryagin, map_sum, map_pow, MvPolynomial.eval_X, map_zero] at hev
    have hsum : (∑ i : Fin n, (if i = ⟨0, hn⟩ then (1 : ℝ) else 0) ^ 2) = 1 := by
      have hterm : ∀ i : Fin n, (if i = ⟨0, hn⟩ then (1 : ℝ) else 0) ^ 2 =
          if i = ⟨0, hn⟩ then (1 : ℝ) else 0 := by
        intro i; split_ifs <;> norm_num
      simp_rw [hterm]
      simp
    rw [hsum] at hev
    exact one_ne_zero hev
  have hp1_eval0 : MvPolynomial.eval (fun _ : Fin n => (0 : ℝ)) (firstPontryagin n) = 0 := by
    simp [firstPontryagin]
  have hp1_inv : isHyperoctahedralInvariant n (firstPontryagin n) := by
    constructor
    · intro σ
      simp only [firstPontryagin, map_sum, map_pow, MvPolynomial.rename_X]
      exact Equiv.sum_comp σ (fun i => (MvPolynomial.X i) ^ 2)
    · intro ε hε
      simp only [firstPontryagin, map_sum, map_pow, MvPolynomial.aeval_X]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, ← map_pow, hε i, map_one, one_mul]
  refine ⟨hp1_ne, hp1_eval0, hp1_inv, ?_⟩
  intro S hS hinj
  have hmem : firstPontryagin n ∈ Ideal.span S :=
    Ideal.subset_span (hS (firstPontryagin n) hp1_inv hp1_eval0)
  have hq0 : Ideal.Quotient.mk (Ideal.span S) (firstPontryagin n) =
      Ideal.Quotient.mk (Ideal.span S) 0 := by
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  exact hp1_ne (hinj hq0)
