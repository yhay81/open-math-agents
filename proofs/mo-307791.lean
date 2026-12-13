import OMAStatements.S_mo_307791

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307791.main) := by
  rintro ⟨p, q, hq, heq⟩
  have h3_eval : (Polynomial.X + (3 : Polynomial ℂ)).eval 0 ≠ 0 := by simp
  have h27_eval : (Polynomial.X + (27 : Polynomial ℂ)).eval 0 ≠ 0 := by simp
  have h3_ne : (Polynomial.X + (3 : Polynomial ℂ)) ≠ 0 := fun h => h3_eval (by simp [h])
  have h27_ne : (Polynomial.X + (27 : Polynomial ℂ)) ≠ 0 := fun h => h27_eval (by simp [h])
  have hX_ne : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
  have hlhs_ne : (Polynomial.X + (3 : Polynomial ℂ)) ^ 3 * (Polynomial.X + 27) * q ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h3_ne) h27_ne) (pow_ne_zero 3 hq)
  have hp_ne : p ≠ 0 := by
    intro hp0
    rw [hp0, zero_pow (by norm_num), mul_zero] at heq
    exact hlhs_ne heq
  have hrhs_ne : (Polynomial.X : Polynomial ℂ) * p ^ 3 ≠ 0 :=
    mul_ne_zero hX_ne (pow_ne_zero 3 hp_ne)
  have hpow3 : ∀ r : Polynomial ℂ, r ≠ 0 →
      Polynomial.rootMultiplicity 0 (r ^ 3) = 3 * Polynomial.rootMultiplicity 0 r := by
    intro r hr
    have h3 : r ^ 3 = r * (r * r) := by ring
    rw [h3, Polynomial.rootMultiplicity_mul (mul_ne_zero hr (mul_ne_zero hr hr)),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hr hr)]
    omega
  have hmul := congrArg (Polynomial.rootMultiplicity 0) heq
  rw [Polynomial.rootMultiplicity_mul hlhs_ne,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 3 h3_ne) h27_ne),
    hpow3 _ h3_ne, hpow3 q hq,
    Polynomial.rootMultiplicity_mul hrhs_ne, hpow3 p hp_ne] at hmul
  have hmX : Polynomial.rootMultiplicity 0 (Polynomial.X : Polynomial ℂ) = 1 := by
    have hX0 : (Polynomial.X : Polynomial ℂ) = Polynomial.X - Polynomial.C 0 := by simp
    rw [hX0, Polynomial.rootMultiplicity_X_sub_C]
    simp
  have hm3 : Polynomial.rootMultiplicity 0 (Polynomial.X + (3 : Polynomial ℂ)) = 0 :=
    Polynomial.rootMultiplicity_eq_zero h3_eval
  have hm27 : Polynomial.rootMultiplicity 0 (Polynomial.X + (27 : Polynomial ℂ)) = 0 :=
    Polynomial.rootMultiplicity_eq_zero h27_eval
  rw [hmX, hm3, hm27] at hmul
  omega
