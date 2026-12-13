import OMAStatements.S_mo_298883

-- Problem: Algebraic Fourier transform and Weyl commutation relations (MathOverflow 298883)
-- Upstream: statements/mo-298883.lean (declaration OMA.S_mo_298883.main)
-- Credit: @yhay81

open OMA.S_mo_298883 in
theorem OMA.solution : type_of% @OMA.S_mo_298883.main := by
  constructor
  · intro A _ x d hxd
    refine ⟨?_, ?_, ?_⟩
    · intro n
      induction n with
      | zero =>
        simpa using hxd
      | succ m ih =>
        have hstep : d * x ^ (m + 2) - x ^ (m + 2) * d =
            (d * x ^ (m + 1) - x ^ (m + 1) * d) * x + x ^ (m + 1) * (d * x - x * d) := by
          simp only [pow_succ, mul_sub, sub_mul, mul_assoc]
          exact (sub_add_sub_cancel _ _ _).symm
        rw [hstep, ih, hxd, mul_one, mul_assoc, ← pow_succ, Nat.cast_succ (m + 1), add_mul, one_mul]
    · simp only [fourierSwap, mul_neg, neg_mul, sub_neg_eq_add]
      rw [← sub_eq_neg_add]
      exact hxd
    · simp [fourierSwap]
  · intro R _
    apply LinearMap.ext
    intro p
    simp [mulX, Polynomial.derivative_mul, Polynomial.derivative_X, add_sub_cancel_right]
