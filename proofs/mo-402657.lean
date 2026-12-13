import OMAStatements.S_mo_402657

/-!
Proof for MathOverflow 402657: vanishing of `f(n)` on cube-divisible numbers and squares of
squarefree numbers via `Nat.factorization`, and evaluation `f(p) = Real.log p` at primes.
Credit: @yhay81
-/

namespace OMA.P_mo_402657

private lemma factorization_le_one_of_squarefree {m p : ℕ} (hm : Squarefree m) (hp : p.Prime) :
    m.factorization p ≤ 1 := by
  by_contra hlt
  have h2 : 2 ≤ m.factorization p := by omega
  have hdvd : p ^ 2 ∣ m := (hp.pow_dvd_iff_le_factorization hm.ne_zero).mpr h2
  have hunit : IsUnit p := hm p (by simpa [sq] using hdvd)
  exact hp.ne_one (Nat.isUnit_iff.mp hunit)

end OMA.P_mo_402657

open ArithmeticFunction OMA.S_mo_402657 OMA.P_mo_402657 in
theorem OMA.solution : type_of% @OMA.S_mo_402657.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n p hp hp3
    unfold f
    have hsum : (∑ d ∈ n.divisors,
        (moebius d : ℝ) * (moebius (n / d) : ℝ) *
          |Real.log ((d : ℝ) / ((n / d : ℕ) : ℝ))|) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      rw [Nat.mem_divisors] at hd
      rcases hd with ⟨hdn, hn0⟩
      by_cases hsd : Squarefree d
      · by_cases hsq : Squarefree (n / d)
        · exfalso
          have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
          have hfac : n.factorization p = d.factorization p + (n / d).factorization p := by
            conv_lhs => rw [← hmul]
            rw [Nat.factorization_mul hsd.ne_zero hsq.ne_zero, Finsupp.add_apply]
          have h3 : 3 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hp3
          have h1 : d.factorization p ≤ 1 := factorization_le_one_of_squarefree hsd hp
          have h2 : (n / d).factorization p ≤ 1 := factorization_le_one_of_squarefree hsq hp
          omega
        · rw [moebius_eq_zero_of_not_squarefree hsq]
          simp
      · rw [moebius_eq_zero_of_not_squarefree hsd]
        simp
    rw [hsum, mul_zero]
  · intro k hk
    unfold f
    have hsum : (∑ d ∈ (k ^ 2).divisors,
        (moebius d : ℝ) * (moebius (k ^ 2 / d) : ℝ) *
          |Real.log ((d : ℝ) / ((k ^ 2 / d : ℕ) : ℝ))|) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      rw [Nat.mem_divisors] at hd
      rcases hd with ⟨hdk, hk20⟩
      by_cases hsd : Squarefree d
      · by_cases hsq : Squarefree (k ^ 2 / d)
        · have hmul : d * (k ^ 2 / d) = k ^ 2 := Nat.mul_div_cancel' hdk
          have heq : d = k ^ 2 / d := by
            apply Nat.eq_of_factorization_eq hsd.ne_zero hsq.ne_zero
            intro p
            by_cases hp : p.Prime
            · have hfac : (k ^ 2).factorization p =
                  d.factorization p + (k ^ 2 / d).factorization p := by
                conv_lhs => rw [← hmul]
                rw [Nat.factorization_mul hsd.ne_zero hsq.ne_zero, Finsupp.add_apply]
              have hkfac : (k ^ 2).factorization p = 2 * k.factorization p := by
                rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
              have h1 : d.factorization p ≤ 1 := factorization_le_one_of_squarefree hsd hp
              have h2 : (k ^ 2 / d).factorization p ≤ 1 := factorization_le_one_of_squarefree hsq hp
              omega
            · rw [Nat.factorization_eq_zero_of_not_prime d hp,
                Nat.factorization_eq_zero_of_not_prime (k ^ 2 / d) hp]
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsd.ne_zero
          rw [← heq, div_self hd0, Real.log_one, abs_zero, mul_zero]
        · rw [moebius_eq_zero_of_not_squarefree hsq]
          simp
      · rw [moebius_eq_zero_of_not_squarefree hsd]
        simp
    rw [hsum, mul_zero]
  · intro p hp
    unfold f
    rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
    rw [Nat.div_one, Nat.div_self hp.pos, moebius_apply_one, moebius_apply_prime hp]
    have hlog_pos : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp.one_le)
    simp only [Int.cast_one, Int.cast_neg, Nat.cast_one, one_div, div_one, Real.log_inv,
      abs_neg, abs_of_nonneg hlog_pos]
    ring
