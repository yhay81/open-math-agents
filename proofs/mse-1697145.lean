import OMAStatements.S_mse_1697145
import Mathlib

open OMA.S_mse_1697145

private lemma pow_two_mod_eq (p n : ℕ) (h36 : (2 : ZMod p) ^ 36 = 1) :
    ((2 ^ n : ℕ) : ZMod p) = ((2 ^ (n % 36) : ℕ) : ZMod p) := by
  have h := Nat.div_add_mod n 36
  conv_lhs => rw [← h]
  push_cast
  rw [pow_add, pow_mul, h36, one_pow, one_mul]

private lemma not_prime_of_dvd_cov (j n p : ℕ) (hp1 : 1 < p) (hp73 : p ≤ 73)
    (hpm : p ∣ 140100870) (h36 : (2 : ZMod p) ^ 36 = 1)
    (hcov : (78557 * 2 ^ (n % 36) + 1) % p = 0) :
    ¬ (coefficient j * 2 ^ n + 1).Prime := by
  intro hprime
  have hdvd : p ∣ coefficient j * 2 ^ n + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    unfold coefficient
    push_cast
    rw [show (140100870 : ZMod p) = 0 from (ZMod.natCast_eq_zero_iff _ _).mpr hpm,
        zero_mul, add_zero]
    have hpow : (2 : ZMod p) ^ n = (2 : ZMod p) ^ (n % 36) := by
      simpa using pow_two_mod_eq p n h36
    rw [hpow]
    have : ((78557 * 2 ^ (n % 36) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hcov)
    simpa using this
  have hge : 78558 ≤ coefficient j * 2 ^ n + 1 := by
    unfold coefficient
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    nlinarith
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h1 | hself <;> omega

private lemma cov_exists : ∀ r : Fin 36,
    ∃ p ∈ ([3, 5, 7, 13, 19, 37, 73] : List ℕ), (78557 * 2 ^ r.val + 1) % p = 0 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mse_1697145.main := by
  intro j
  constructor
  · exact ⟨39278 + 70050435 * j, by unfold coefficient; ring⟩
  · intro n
    obtain ⟨p, hpmem, hcov⟩ := cov_exists ⟨n % 36, Nat.mod_lt _ (by norm_num)⟩
    have hprops : 1 < p ∧ p ≤ 73 ∧ p ∣ 140100870 ∧ (2 : ZMod p) ^ 36 = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpmem
      rcases hpmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by norm_num, by norm_num, by decide, by decide⟩
    exact not_prime_of_dvd_cov j n p hprops.1 hprops.2.1 hprops.2.2.1 hprops.2.2.2 hcov
