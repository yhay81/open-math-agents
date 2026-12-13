import OMAStatements.S_mo_393574

open OMA.S_mo_393574

theorem OMA.solution : type_of% @OMA.S_mo_393574.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro q
    simpa [projPoly, mul_comm] using geom_sum_mul q (n + 1)
  · simp [projPoly]
  · induction n with
    | zero => simp [projPoly]
    | succ k ih =>
      rw [projPoly, Finset.sum_range_succ, ← projPoly, ih]
      by_cases hk : Even k
      · have hnot : ¬ Even (k + 1) := by
          rw [Nat.even_add_one]
          exact not_not.mpr hk
        rw [if_pos hk, if_neg hnot, pow_succ, hk.neg_one_pow]
        simp
      · have hev : Even (k + 1) := by
          rw [Nat.even_add_one]
          exact hk
        rw [if_neg hk, if_pos hev, hev.neg_one_pow]
        simp
