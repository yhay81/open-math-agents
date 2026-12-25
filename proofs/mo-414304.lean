import OMAStatements.S_mo_414304
import Mathlib

open OMA.S_mo_414304 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_414304.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
    · simp [gottsche2, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, Finset.Nat.sum_antidiagonal_succ]
    · simp [gottsche2, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, Finset.Nat.sum_antidiagonal_succ]
    · simp [gottsche2, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, Finset.Nat.sum_antidiagonal_succ]
      ring
    · simp [gottsche2, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]
      norm_num
  · intro d₁ d₂
    dsimp only
    have heven : ∀ d : ℤ, 2 ∣ (d + 2) * (d + 1) := fun d => by
      rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨k1, hk1⟩ := heven d₁
      obtain ⟨k2, hk2⟩ := heven d₂
      have h1 : (d₁ + 2) * (d₁ + 1) / 2 = k1 := by rw [hk1]; omega
      have h2 : (d₂ + 2) * (d₂ + 1) / 2 = k2 := by rw [hk2]; omega
      rw [h1, h2]
      linarith [hk1, hk2]
    · rintro ⟨rfl, rfl⟩; norm_num
    · rintro ⟨rfl, rfl⟩; norm_num
    · rintro ⟨rfl, rfl⟩; norm_num
  · intro α _ A B
    exact ⟨le_min (Finset.card_le_card Finset.inter_subset_left)
      (Finset.card_le_card Finset.inter_subset_right), Finset.card_union_add_card_inter A B⟩
