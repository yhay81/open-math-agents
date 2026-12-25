import OMAStatements.S_mse_698138
import Mathlib

private theorem int_prime_iff_nat {x : ℤ} (hx : 0 ≤ x) : Prime x ↔ x.toNat.Prime := by
  have h := Int.prime_iff_natAbs_prime (k := x)
  rw [h]
  have habs : x.natAbs = x.toNat := by omega
  rw [habs]

private theorem factor_6k_pm1 {m : ℤ} (hm : 5 ≤ m) (hnp : ¬ Prime m)
    (hcop : m % 6 = 1 ∨ m % 6 = 5) :
    ∃ u v : ℤ, 5 ≤ u ∧ 5 ≤ v ∧ u * v = m ∧ (u % 6 = 1 ∨ u % 6 = 5) ∧ (v % 6 = 1 ∨ v % 6 = 5) := by
  have hnn : 0 ≤ m := by omega
  have hnpN : ¬ m.toNat.Prime := by rwa [int_prime_iff_nat hnn] at hnp
  have hmN : 2 ≤ m.toNat := by omega
  set d := m.toNat.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ m.toNat := Nat.minFac_dvd m.toNat
  set q := m.toNat / d
  have hmul : d * q = m.toNat := Nat.mul_div_cancel' hd_dvd
  have hd_ge2 : 2 ≤ d := hd_prime.two_le
  have hq_ge2 : 2 ≤ q := by
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (by omega)
    have hq_ne1 : q ≠ 1 := by
      intro h1; rw [h1, mul_one] at hmul; exact hnpN (hmul ▸ hd_prime)
    omega
  have hmulZ : (d : ℤ) * (q : ℤ) = m := by
    have : ((d * q : ℕ) : ℤ) = (m.toNat : ℤ) := by exact_mod_cast hmul
    simpa [Int.toNat_of_nonneg hnn] using this
  have hd2 : d % 2 ≠ 0 := by
    intro h
    have : (2 : ℤ) ∣ m := hmulZ ▸ dvd_mul_of_dvd_left (by exact_mod_cast Nat.dvd_of_mod_eq_zero h) _
    omega
  have hq2 : q % 2 ≠ 0 := by
    intro h
    have : (2 : ℤ) ∣ m := hmulZ ▸ dvd_mul_of_dvd_right (by exact_mod_cast Nat.dvd_of_mod_eq_zero h) _
    omega
  have hd3 : d % 3 ≠ 0 := by
    intro h
    have : (3 : ℤ) ∣ m := hmulZ ▸ dvd_mul_of_dvd_left (by exact_mod_cast Nat.dvd_of_mod_eq_zero h) _
    omega
  have hq3 : q % 3 ≠ 0 := by
    intro h
    have : (3 : ℤ) ∣ m := hmulZ ▸ dvd_mul_of_dvd_right (by exact_mod_cast Nat.dvd_of_mod_eq_zero h) _
    omega
  refine ⟨(d : ℤ), (q : ℤ), by omega, by omega, hmulZ, by omega, by omega⟩

theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · rintro ⟨hp1, hp2⟩ ⟨a, b, ha, hb, hform⟩
    rcases hform with h | h | h | h
    · have hfac : (6 * a + 1) * (6 * b + 1) = 6 * k + 1 := by rw [h]; ring
      have hne1 : ¬ IsUnit (6 * a + 1) := by rw [Int.isUnit_iff]; omega
      have hne2 : ¬ IsUnit (6 * b + 1) := by rw [Int.isUnit_iff]; omega
      exact (hp2.irreducible.isUnit_or_isUnit hfac.symm).elim hne1 hne2
    · have hfac : (6 * a - 1) * (6 * b - 1) = 6 * k + 1 := by rw [h]; ring
      have hne1 : ¬ IsUnit (6 * a - 1) := by rw [Int.isUnit_iff]; omega
      have hne2 : ¬ IsUnit (6 * b - 1) := by rw [Int.isUnit_iff]; omega
      exact (hp2.irreducible.isUnit_or_isUnit hfac.symm).elim hne1 hne2
    · have hfac : (6 * a - 1) * (6 * b + 1) = 6 * k - 1 := by rw [h]; ring
      have hne1 : ¬ IsUnit (6 * a - 1) := by rw [Int.isUnit_iff]; omega
      have hne2 : ¬ IsUnit (6 * b + 1) := by rw [Int.isUnit_iff]; omega
      exact (hp1.irreducible.isUnit_or_isUnit hfac.symm).elim hne1 hne2
    · have hfac : (6 * a + 1) * (6 * b - 1) = 6 * k - 1 := by rw [h]; ring
      have hne1 : ¬ IsUnit (6 * a + 1) := by rw [Int.isUnit_iff]; omega
      have hne2 : ¬ IsUnit (6 * b - 1) := by rw [Int.isUnit_iff]; omega
      exact (hp1.irreducible.isUnit_or_isUnit hfac.symm).elim hne1 hne2
  · intro hex
    by_contra hnot
    rw [not_and_or] at hnot
    rcases hnot with hnp1 | hnp2
    · obtain ⟨u, v, hu, hv, huv, hum, hvm⟩ := factor_6k_pm1 (by omega) hnp1 (by omega)
      set p := u / 6
      set q := v / 6
      rcases hum with hu1 | hu5 <;> rcases hvm with hv1 | hv5
      · have hu_eq : u = 6 * p + 1 := by omega
        have hv_eq : v = 6 * q + 1 := by omega
        have : 6 * k - 1 = 6 * (6 * p * q + p + q) + 1 := by rw [← huv, hu_eq, hv_eq]; ring
        omega
      · have hu_eq : u = 6 * p + 1 := by omega
        have hv_eq : v = 6 * (q + 1) - 1 := by omega
        have hk_eq : k = 6 * p * (q + 1) - p + (q + 1) := by
          have : 6 * k - 1 = 6 * (6 * p * (q + 1) - p + (q + 1)) - 1 := by rw [← huv, hu_eq, hv_eq]; ring
          omega
        exact hex ⟨p, q + 1, by omega, by omega, Or.inr (Or.inr (Or.inr hk_eq))⟩
      · have hu_eq : u = 6 * (p + 1) - 1 := by omega
        have hv_eq : v = 6 * q + 1 := by omega
        have hk_eq : k = 6 * (p + 1) * q + (p + 1) - q := by
          have : 6 * k - 1 = 6 * (6 * (p + 1) * q + (p + 1) - q) - 1 := by rw [← huv, hu_eq, hv_eq]; ring
          omega
        exact hex ⟨p + 1, q, by omega, by omega, Or.inr (Or.inr (Or.inl hk_eq))⟩
      · have hu_eq : u = 6 * (p + 1) - 1 := by omega
        have hv_eq : v = 6 * (q + 1) - 1 := by omega
        have : 6 * k - 1 = 6 * (6 * (p + 1) * (q + 1) - (p + 1) - (q + 1)) + 1 := by rw [← huv, hu_eq, hv_eq]; ring
        omega
    · obtain ⟨u, v, hu, hv, huv, hum, hvm⟩ := factor_6k_pm1 (by omega) hnp2 (by omega)
      set p := u / 6
      set q := v / 6
      rcases hum with hu1 | hu5 <;> rcases hvm with hv1 | hv5
      · have hu_eq : u = 6 * p + 1 := by omega
        have hv_eq : v = 6 * q + 1 := by omega
        have hk_eq : k = 6 * p * q + p + q := by
          have : 6 * k + 1 = 6 * (6 * p * q + p + q) + 1 := by rw [← huv, hu_eq, hv_eq]; ring
          omega
        exact hex ⟨p, q, by omega, by omega, Or.inl hk_eq⟩
      · have hu_eq : u = 6 * p + 1 := by omega
        have hv_eq : v = 6 * (q + 1) - 1 := by omega
        have : 6 * k + 1 = 6 * (6 * p * (q + 1) - p + (q + 1)) - 1 := by rw [← huv, hu_eq, hv_eq]; ring
        omega
      · have hu_eq : u = 6 * (p + 1) - 1 := by omega
        have hv_eq : v = 6 * q + 1 := by omega
        have : 6 * k + 1 = 6 * (6 * (p + 1) * q + (p + 1) - q) - 1 := by rw [← huv, hu_eq, hv_eq]; ring
        omega
      · have hu_eq : u = 6 * (p + 1) - 1 := by omega
        have hv_eq : v = 6 * (q + 1) - 1 := by omega
        have hk_eq : k = 6 * (p + 1) * (q + 1) - (p + 1) - (q + 1) := by
          have : 6 * k + 1 = 6 * (6 * (p + 1) * (q + 1) - (p + 1) - (q + 1)) + 1 := by rw [← huv, hu_eq, hv_eq]; ring
          omega
        exact hex ⟨p + 1, q + 1, by omega, by omega, Or.inr (Or.inl hk_eq)⟩
