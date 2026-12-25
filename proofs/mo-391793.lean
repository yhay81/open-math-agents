import OMAStatements.S_mo_391793

theorem OMA.solution : type_of% @OMA.S_mo_391793.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set s₀ : ℂ := 2 * ((k + 1 : ℕ) : ℂ) + 1
  have hzero : riemannZeta (-2 * ((k + 1 : ℕ) : ℂ)) = 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using riemannZeta_neg_two_mul_nat_add_one k
  have hre : 1 < s₀.re := by
    have : s₀.re = 2 * (k + 1 : ℝ) + 1 := by simp [s₀]
    linarith
  have hne_neg : ∀ m : ℕ, s₀ ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hne_one : s₀ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hF_diff : DifferentiableAt ℂ
      (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * riemannZeta s) s₀ := by
    refine (((differentiableAt_const (2 : ℂ)).mul ?_).mul ?_).mul ?_
    · exact ((hasDerivAt_id s₀).neg.const_cpow (Or.inl h2pi_ne)).differentiableAt
    · exact Complex.differentiableAt_Gamma s₀ hne_neg
    · exact differentiableAt_riemannZeta hne_one
  have hcos_eq : Complex.cos ((Real.pi : ℂ) * s₀ / 2) = 0 := by
    have hr : (Real.pi : ℂ) * s₀ / 2 = ↑(Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * Real.pi) := by
      simp [s₀]; push_cast; ring
    rw [hr, ← Complex.ofReal_cos, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two]
    simp
  have hsin_eq : Complex.sin ((Real.pi : ℂ) * s₀ / 2) = (-1 : ℂ) ^ (k + 1) := by
    have hr : (Real.pi : ℂ) * s₀ / 2 = ↑(Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * Real.pi) := by
      simp [s₀]; push_cast; ring
    rw [hr, ← Complex.ofReal_sin, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
    push_cast; ring
  have hcos_deriv : HasDerivAt (fun s : ℂ => Complex.cos ((Real.pi : ℂ) * s / 2))
      (-((-1 : ℂ) ^ (k + 1)) * ((Real.pi : ℂ) / 2)) s₀ := by
    have hl : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) * s / 2) ((Real.pi : ℂ) / 2) s₀ := by
      simpa using ((hasDerivAt_id s₀).const_mul (Real.pi : ℂ)).div_const (2 : ℂ)
    have hc := (Complex.hasDerivAt_cos ((Real.pi : ℂ) * s₀ / 2)).comp s₀ hl
    rwa [hsin_eq] at hc
  have hrhs_deriv : HasDerivAt
      (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s)
      ((2 * (2 * (Real.pi : ℂ)) ^ (-s₀) * Complex.Gamma s₀ * riemannZeta s₀) *
        (-((-1 : ℂ) ^ (k + 1)) * ((Real.pi : ℂ) / 2))) s₀ := by
    have hm := hF_diff.hasDerivAt.mul hcos_deriv
    rw [hcos_eq, mul_zero, zero_add] at hm
    refine hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp only [Pi.mul_apply]; ring)
  have hev : (fun s : ℂ => riemannZeta (1 - s)) =ᶠ[nhds s₀]
      (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s) := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hre] with s hs
    apply riemannZeta_one_sub
    · intro m hm
      have := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · intro h1; have := congrArg Complex.re h1; simp at this; linarith
  have hcomp_deriv : HasDerivAt (fun s : ℂ => riemannZeta (1 - s))
      ((2 * (2 * (Real.pi : ℂ)) ^ (-s₀) * Complex.Gamma s₀ * riemannZeta s₀) *
        (-((-1 : ℂ) ^ (k + 1)) * ((Real.pi : ℂ) / 2))) s₀ :=
    hrhs_deriv.congr_of_eventuallyEq hev
  have hval : 1 - (-2 * ((k + 1 : ℕ) : ℂ)) = s₀ := by simp [s₀]; ring
  have hzd : HasDerivAt riemannZeta
      ((-1) ^ (k + 1) * ((2 * (k + 1)).factorial : ℂ) * riemannZeta s₀ /
        (2 * (2 * (Real.pi : ℂ)) ^ (2 * (k + 1))))
      (-2 * ((k + 1 : ℕ) : ℂ)) := by
    have hsub : HasDerivAt (fun z : ℂ => 1 - z) (-1 : ℂ) (-2 * ((k + 1 : ℕ) : ℂ)) := by
      simpa using (hasDerivAt_id (-2 * ((k + 1 : ℕ) : ℂ))).const_sub (1 : ℂ)
    have hc := (hval ▸ hcomp_deriv).comp (-2 * ((k + 1 : ℕ) : ℂ)) hsub
    have hfun : ((fun s : ℂ => riemannZeta (1 - s)) ∘ fun z : ℂ => 1 - z) = riemannZeta := by
      funext z; simp
    rw [hfun] at hc
    refine hc.congr_deriv ?_
    have hgam : Complex.Gamma s₀ = ((2 * (k + 1)).factorial : ℂ) := by
      have : s₀ = ((2 * (k + 1) : ℕ) : ℂ) + 1 := by simp [s₀]
      rw [this, Complex.Gamma_nat_eq_factorial]
    have hcpow : (2 * (Real.pi : ℂ)) ^ (-s₀) =
        ((2 * (Real.pi : ℂ)) ^ (2 * (k + 1)) * (2 * (Real.pi : ℂ)))⁻¹ := by
      have : s₀ = ((2 * (k + 1) + 1 : ℕ) : ℂ) := by simp [s₀]
      rw [this, Complex.cpow_neg, Complex.cpow_natCast, pow_succ]
    rw [hval, hgam, hcpow]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, h2pi_ne]
  refine ⟨hzero, hzd, ?_⟩
  rw [hzd.deriv]
  have hz_ne : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
  have hfac : ((2 * (k + 1)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hfac) hz_ne)
    (mul_ne_zero two_ne_zero (pow_ne_zero _ h2pi_ne))
