import OMAStatements.S_mo_358583
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp hp5
  have hmod24 : p ^ 2 % 24 = 1 := by
    have hnd2 : ¬ 2 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp h
      omega
    have hnd3 : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
      omega
    have hm2 : p % 2 = 1 := by omega
    have hm3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hr : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
        p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
    rcases hr with h | h | h | h | h | h | h | h <;>
      simp [Nat.pow_mod, h]
  have hdvd24 : 24 ∣ p ^ 2 - 1 := by
    have : (p ^ 2 - 1) % 24 = 0 := by
      have hp1 : 1 ≤ p ^ 2 := by nlinarith
      omega
    exact Nat.dvd_of_mod_eq_zero this
  have hq : 24 * ((p ^ 2 - 1) / 24) + 1 = p ^ 2 := by
    have hp1 : 1 ≤ p ^ 2 := by nlinarith
    have := Nat.mul_div_cancel' hdvd24
    omega
  have hq_ge : p * (p / 24) < (p ^ 2 - 1) / 24 := by
    have hlt : 24 * (p * (p / 24)) + 1 < p ^ 2 := by
      have hdiv := Nat.div_add_mod p 24
      have hrem : p % 24 ≠ 0 := by
        intro h0
        have : 2 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp this
        omega
      have hrem1 : 1 ≤ p % 24 := Nat.one_le_iff_ne_zero.mpr hrem
      have hmul_lt : p * (24 * (p / 24)) + 1 < p * p := by
        have hlt1 : 24 * (p / 24) + 1 ≤ p := by omega
        have hmul1 : p * (24 * (p / 24) + 1) ≤ p * p := Nat.mul_le_mul_left p hlt1
        have hdist : p * (24 * (p / 24) + 1) = p * (24 * (p / 24)) + p := by ring
        omega
      have hlhs : 24 * (p * (p / 24)) = p * (24 * (p / 24)) := by ring
      have hrhs : p ^ 2 = p * p := by ring
      omega
    omega
  have hq_lt : (p ^ 2 - 1) / 24 < p * (p / 24) + p := by
    have hdiv := Nat.div_add_mod p 24
    have hrem_lt : p % 24 < 24 := Nat.mod_lt p (by decide)
    nlinarith
  have hdvd_x : p ∣ 24 * ((p ^ 2 - 1) / 24 - p * (p / 24)) + 1 := by
    have hle : p * (p / 24) ≤ (p ^ 2 - 1) / 24 := le_of_lt hq_ge
    have heq : 24 * ((p ^ 2 - 1) / 24 - p * (p / 24)) + 1 + p * (24 * (p / 24)) = p ^ 2 := by
      have := Nat.mul_sub_left_distrib 24 ((p ^ 2 - 1) / 24) (p * (p / 24))
      rw [Nat.mul_sub_left_distrib]
      have hcomm : p * (24 * (p / 24)) = 24 * (p * (p / 24)) := by ring
      have := hq
      omega
    have h1 : p ∣ p ^ 2 := dvd_pow_self p (by decide)
    have h2 : p ∣ p * (24 * (p / 24)) := dvd_mul_right p _
    exact (Nat.dvd_add_left h2).mp (heq.symm ▸ h1)
  refine ⟨by omega, by omega, hdvd_x, ?_⟩
  intro y hy1 hy2 hy
  have hsub : p ∣ 24 * (((p ^ 2 - 1) / 24 - p * (p / 24)) - y) := by
    have h1 : 24 * (((p ^ 2 - 1) / 24 - p * (p / 24)) - y) + (24 * y + 1) =
        24 * ((p ^ 2 - 1) / 24 - p * (p / 24)) + 1 := by
      have hle := Nat.mul_le_mul_left 24 (le_of_lt hy2)
      rw [Nat.mul_sub_left_distrib]
      omega
    exact (Nat.dvd_add_left hy).mp (h1.symm ▸ hdvd_x)
  have hcop : Nat.Coprime p 24 := by
    refine hp.coprime_iff_not_dvd.mpr fun h => ?_
    have : p ≤ 24 := Nat.le_of_dvd (by decide) h
    interval_cases p <;> (try exact absurd hp (by decide)) <;> exact absurd h (by decide)
  have hdvd_diff : p ∣ ((p ^ 2 - 1) / 24 - p * (p / 24)) - y := hcop.dvd_of_dvd_mul_left hsub
  have hle_diff := Nat.le_of_dvd (by omega) hdvd_diff
  omega
