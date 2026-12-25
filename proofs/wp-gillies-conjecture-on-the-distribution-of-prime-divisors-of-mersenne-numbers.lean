import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers
import Mathlib

theorem OMA.solution :
    type_of% @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main := by
  intro p q hp hp2 hq hdvd
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    intro h
    subst h
    have hp1 : 1 ≤ p := hp.one_le
    have hpow : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
    have hge : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    have hodd : ¬ 2 ∣ 2 ^ p - 1 := by omega
    exact hodd (by simpa [mersenne] using hdvd)
  have hqodd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left hq2
  have h2dvdq : 2 ∣ q - 1 := by omega
  have h2p_eq : (2 : ZMod q) ^ p = 1 := by
    have hsub : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_two_pow
    have hz : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).mpr (by simpa [mersenne] using hdvd)
    rw [Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) this
    have := hq.two_le
    omega
  have h2ne1 : (2 : ZMod q) ≠ 1 := by
    intro h
    have hz : ((1 : ℕ) : ZMod q) = 0 := by
      have hsub : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h
      have h21 : (2 : ZMod q) - 1 = 1 := by norm_num
      rw [h21] at hsub
      simpa using hsub
    have : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp hz
    exact hq.not_dvd_one this
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2ne0
  have hup : u ^ p = 1 := by ext; simp [u, h2p_eq]
  have hu1 : u ≠ 1 := by intro h; apply h2ne1; simpa [u] using congrArg Units.val h
  have hord_dvd : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hup
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h; exact hu1 (orderOf_eq_one_iff.mp h)
  have hord : orderOf u = p := (Nat.dvd_prime hp).mp hord_dvd |>.resolve_left hord_ne1
  have hp_dvd : p ∣ q - 1 := by
    rw [← hord]
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    rw [← hcard]
    exact orderOf_dvd_card
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro h
    have := (Nat.dvd_prime hp).mp h |>.resolve_left (by norm_num)
    exact hp2 this.symm
  have h2pdvd : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2dvdq hp_dvd
  have hqgt : 0 < q - 1 := by have := hq.two_le; omega
  have hle : 2 * p ≤ q - 1 := Nat.le_of_dvd hqgt h2pdvd
  exact ⟨h2pdvd, by omega⟩
