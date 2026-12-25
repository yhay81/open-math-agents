import OMAStatements.S_mo_412239

theorem OMA.solution : type_of% @OMA.S_mo_412239.main := by
  intro u v a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [OMA.S_mo_412239.sigma] <;> ring
  · ext <;> simp [OMA.S_mo_412239.sigma] <;> ring
  · ext <;> simp [OMA.S_mo_412239.sigma]
  · simp [OMA.S_mo_412239.hnormSq, OMA.S_mo_412239.sigma, Complex.normSq_conj, add_comm]
  · intro hv lam h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [OMA.S_mo_412239.sigma] at h1 h2
    have hconj_v2 : starRingEnd ℂ v.2 = -(lam * v.1) := by
      linear_combination -h1
    have hconj_h2 : v.1 = starRingEnd ℂ lam * starRingEnd ℂ v.2 := by
      have := congrArg (starRingEnd ℂ) h2
      simpa [map_mul] using this
    have hv1_eq : (1 + (Complex.normSq lam : ℂ)) * v.1 = 0 := by
      have hmul : lam * starRingEnd ℂ lam = (Complex.normSq lam : ℂ) := Complex.mul_conj lam
      rw [hconj_v2] at hconj_h2
      linear_combination hconj_h2 - hmul * v.1
    have hpos : (1 + (Complex.normSq lam : ℂ)) ≠ 0 := by
      exact_mod_cast (show (0 : ℝ) < 1 + Complex.normSq lam by linarith [Complex.normSq_nonneg lam]).ne'
    have h1z : v.1 = 0 := (mul_eq_zero.mp hv1_eq).resolve_left hpos
    rw [h1z, mul_zero, neg_zero] at hconj_v2
    have h2z : v.2 = 0 := (map_eq_zero (starRingEnd ℂ)).mp hconj_v2
    exact hv (Prod.ext h1z h2z)
