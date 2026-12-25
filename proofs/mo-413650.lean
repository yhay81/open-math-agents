import OMAStatements.S_mo_413650

theorem OMA.solution : type_of% @OMA.S_mo_413650.main := by
  intro n r p hr
  have hformula : ∀ k : ℕ, OMA.S_mo_413650.twoRhoPairMu n k = (k : ℤ) * ((n : ℤ) - (k : ℤ)) := by
    intro k
    induction k with
    | zero => simp [OMA.S_mo_413650.twoRhoPairMu]
    | succ k ih =>
      simp only [OMA.S_mo_413650.twoRhoPairMu, Finset.sum_range_succ] at ih ⊢
      rw [ih]
      push_cast
      ring
  refine ⟨hformula r, ?_, ?_, ?_, ?_⟩
  · rw [hformula r, hformula (n - r), Nat.cast_sub hr]
    ring
  · intro hr0 hrn
    rw [hformula r]
    have h1 : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr0
    have h2 : (0 : ℤ) < (n : ℤ) - (r : ℤ) := by omega
    exact mul_pos h1 h2
  · rw [← pow_add, Nat.add_sub_cancel' hr]
  · intro hp hr1
    exact Nat.one_lt_pow (by omega) (by omega)
