import OMAStatements.S_mo_263574
import Mathlib

open OMA.S_mo_263574

theorem OMA.solution : type_of% @OMA.S_mo_263574.main := by
  have hzero : ∀ (k : Type _) [Field k] [CharZero k] (x y : k),
      (∀ n : ℕ, 1 ≤ n → (gA n x y = (0, 0) ↔ x = 0 ∧ y = 0)) ∧
      (∀ n : ℕ, 4 ≤ n → (gD n x y = (0, 0) ↔ x = 0 ∧ y = 0)) ∧
      (gE6 x y = (0, 0) ↔ x = 0 ∧ y = 0) ∧
      (gE7 x y = (0, 0) ↔ x = 0 ∧ y = 0) ∧
      (gE8 x y = (0, 0) ↔ x = 0 ∧ y = 0) := by
    intro k _ _ x y
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      simp only [gA, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, hy⟩
        have hnc : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2 : (2 : k) ≠ 0 := two_ne_zero
        have hx0 : x ^ n = 0 := by
          rcases mul_eq_zero.mp hx with h | h
          · exact absurd (neg_eq_zero.mp h) hnc
          · exact h
        exact ⟨eq_zero_of_pow_eq_zero hx0, (mul_eq_zero.mp hy).resolve_left h2⟩
      · rintro ⟨rfl, rfl⟩
        simp [zero_pow (by omega : n ≠ 0)]
    · intro n hn
      simp only [gD, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        have h2ne : (2 : k) ≠ 0 := two_ne_zero
        have hxy : x * y = 0 := by
          rw [mul_assoc] at h2
          exact (mul_eq_zero.mp h2).resolve_left h2ne
        have hnc : ((n - 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rcases mul_eq_zero.mp hxy with rfl | hy
        · simp only [zero_pow (by omega : n - 2 ≠ 0), mul_zero, sub_zero] at h1
          exact ⟨rfl, eq_zero_of_pow_eq_zero h1⟩
        · rw [hy, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at h1
          have hxpow : x ^ (n - 2) = 0 := (mul_eq_zero.mp h1).resolve_left hnc
          exact ⟨eq_zero_of_pow_eq_zero hxpow, hy⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by simp only [zero_pow (by omega : n - 2 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_self],
               by simp only [mul_zero]⟩
    · simp only [gE6, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, hy⟩
        have h4 : (-4 : k) ≠ 0 := neg_ne_zero.mpr (by norm_num)
        have h3 : (3 : k) ≠ 0 := by norm_num
        exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left h4),
               eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy).resolve_left h3)⟩
      · rintro ⟨rfl, rfl⟩; simp
    · simp only [gE7, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : (-3 : k) ≠ 0 := neg_ne_zero.mpr (by norm_num)
        have h3' : (3 : k) ≠ 0 := by norm_num
        have hx2y : x ^ 2 * y = 0 := by
          rw [mul_assoc] at h1
          exact (mul_eq_zero.mp h1).resolve_left h3
        rcases mul_eq_zero.mp hx2y with hx2 | hy
        · have hx0 : x = 0 := eq_zero_of_pow_eq_zero hx2
          rw [hx0, zero_pow (by norm_num : 3 ≠ 0), sub_zero] at h2
          exact ⟨hx0, eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left h3')⟩
        · rw [hy, zero_pow two_ne_zero, mul_zero, zero_sub, neg_eq_zero] at h2
          exact ⟨eq_zero_of_pow_eq_zero h2, hy⟩
      · rintro ⟨rfl, rfl⟩; simp
    · simp only [gE8, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, hy⟩
        have h5 : (-5 : k) ≠ 0 := neg_ne_zero.mpr (by norm_num)
        have h3 : (3 : k) ≠ 0 := by norm_num
        exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left h5),
               eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy).resolve_left h3)⟩
      · rintro ⟨rfl, rfl⟩; simp
  refine ⟨hzero, ?_, ?_, ?_⟩
  · intro k _ _ t ht x y
    have hz := hzero k x y
    refine ⟨fun n hn hg => ?_, fun n hn hg => ?_, fun hg => ?_, fun hg => ?_, fun hg => ?_⟩
    · obtain ⟨hx, hy⟩ := (hz.1 n hn).mp hg; subst hx hy
      simp [fA, zero_pow (by omega : n + 1 ≠ 0), ht.symm]
    · obtain ⟨hx, hy⟩ := (hz.2.1 n hn).mp hg; subst hx hy
      simp [fD, zero_pow (by omega : n - 1 ≠ 0), ht.symm]
    · obtain ⟨hx, hy⟩ := hz.2.2.1.mp hg; subst hx hy
      simp [fE6, ht.symm]
    · obtain ⟨hx, hy⟩ := hz.2.2.2.1.mp hg; subst hx hy
      simp [fE7, ht.symm]
    · obtain ⟨hx, hy⟩ := hz.2.2.2.2.mp hg; subst hx hy
      simp [fE8, ht.symm]
  · intro k _ _
    refine ⟨fun n _ => ?_, ?_, ?_⟩
    · rw [Module.finrank_pi_fintype]; simp
    · rw [Module.finrank_pi_fintype]; simp
    · rw [Module.finrank_pi_fintype]; simp
  · intro d hd
    refine ⟨?_, fun h => by subst h; norm_num, fun h => by subst h; norm_num⟩
    have := Nat.even_mul_pred_self (d - 1)
    rw [show (d - 1) - 1 = d - 2 by omega] at this
    exact even_iff_two_dvd.mp this
