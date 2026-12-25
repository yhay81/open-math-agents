import OMAStatements.S_mo_186162
import Mathlib

open OMA.S_mo_186162

theorem OMA.solution : type_of% @OMA.S_mo_186162.main := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro A _ a b c
    unfold lieBr
    refine ⟨sub_self _, by noncomm_ring, by noncomm_ring, by noncomm_ring⟩
  · intro n hn
    unfold lieDim
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Nat.factorial_succ]
  · intro R _ k a
    unfold res0
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    by_cases hk : k = 0
    · subst hk; simp
    · have hne : k - 1 ≠ -1 := by omega
      change Finsupp.single (k - 1) ((k : R) * a) (-1) = 0
      exact Finsupp.single_eq_of_ne hne.symm
