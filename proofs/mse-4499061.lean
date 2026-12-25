import OMAStatements.S_mse_4499061
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h2
  rcases hp.odd_of_ne_two h2 with ⟨k, rfl⟩
  have hk : 1 ≤ k := by have := hp.two_le; omega
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  dsimp only
  rw [hdiv, hsub]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2pos : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  refine ⟨?_, by omega, ?_⟩
  · have hmul : (2 ^ k + 1) * (2 ^ k - 1) = 2 ^ (2 * k) - 1 := by
      zify [hpos, (show 1 ≤ 2 ^ (2 * k) from Nat.one_le_two_pow)]
      rw [show (2 : ℤ) ^ (2 * k) = ((2 : ℤ) ^ k) ^ 2 by rw [← pow_mul]; congr 1; omega]
      ring
    rw [hmul]
    have hpow : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ, mul_comm]
    have h1le : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
    rw [hpow]
    omega
  · have hodd_b : Odd (2 ^ k - 1) := by
      have hev : Even (2 ^ k) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      rcases hev with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by omega
      exact ⟨m - 1, by omega⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (2 ^ k + 1) (2 ^ k - 1) ∣ 2 := by
      have h1 := Nat.gcd_dvd_left (2 ^ k + 1) (2 ^ k - 1)
      have h2 := Nat.gcd_dvd_right (2 ^ k + 1) (2 ^ k - 1)
      have hsub2 := Nat.dvd_sub h1 h2
      rwa [show (2 ^ k + 1) - (2 ^ k - 1) = 2 by omega] at hsub2
    rcases (Nat.dvd_prime Nat.prime_two).mp hd1 with h | h
    · exact h
    · exfalso
      have h2dvd : 2 ∣ 2 ^ k - 1 := by
        have hd := Nat.gcd_dvd_right (2 ^ k + 1) (2 ^ k - 1)
        rwa [h] at hd
      rcases hodd_b with ⟨m, hm⟩
      omega
