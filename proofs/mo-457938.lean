import OMAStatements.S_mo_457938
import Mathlib

open OMA.S_mo_457938

theorem OMA.solution : type_of% @OMA.S_mo_457938.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p x
    ring
  · intro p
    have hmod : (p - p ^ 3) % 3 = 0 := by
      have hm : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hm with h | h | h
      · have h1 : p = 3 * (p / 3) := by omega
        rw [h1]; ring_nf; omega
      · have h1 : p = 3 * (p / 3) + 1 := by omega
        rw [h1]; ring_nf; omega
      · have h1 : p = 3 * (p / 3) + 2 := by omega
        rw [h1]; ring_nf; omega
    exact Int.dvd_of_emod_eq_zero hmod
  · intro p hp hgt
    have hndvd : ¬ (3 : ℕ) ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
      omega
    have hm : (p : ℤ) % 3 = 1 ∨ (p : ℤ) % 3 = 2 := by
      have h1 : p % 3 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
      omega
    have hdvd3 : (3 : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
      apply Int.dvd_of_emod_eq_zero
      rcases hm with h | h
      · have h1 : (p : ℤ) = 3 * ((p : ℤ) / 3) + 1 := by omega
        rw [h1]; ring_nf; omega
      · have h1 : (p : ℤ) = 3 * ((p : ℤ) / 3) + 2 := by omega
        rw [h1]; ring_nf; omega
    obtain ⟨q, hq⟩ := hdvd3
    have hqpos : 0 < q := by
      have hp4 : (4 : ℤ) ≤ p := by exact_mod_cast hgt
      nlinarith
    have hc4 : c4 (p : ℤ) = -(p : ℤ) * (((p : ℤ) ^ 2 - 1) / 3) := by
      unfold c4
      have hfac : (p : ℤ) - (p : ℤ) ^ 3 = 3 * (-(p : ℤ) * q) := by
        linear_combination -(p : ℤ) * hq
      have hdiv : ((p : ℤ) ^ 2 - 1) / 3 = q := by
        rw [hq]; omega
      rw [hfac, hdiv]
      omega
    have hneg : c4 (p : ℤ) < 0 := by
      rw [hc4]
      have hdiv : ((p : ℤ) ^ 2 - 1) / 3 = q := by rw [hq]; omega
      rw [hdiv]
      have hp4 : (4 : ℤ) ≤ p := by exact_mod_cast hgt
      nlinarith
    exact ⟨⟨q, hq⟩, hc4, hneg, ne_of_lt hneg⟩
  · intro p hp hgt hdvd
    have hndvd3 : ¬ (3 : ℕ) ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
      omega
    have hm : (p : ℤ) % 3 = 1 ∨ (p : ℤ) % 3 = 2 := by
      have h1 : p % 3 ≠ 0 := fun h => hndvd3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have hdvd3 : (3 : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
      apply Int.dvd_of_emod_eq_zero
      rcases hm with h | h
      · have h1 : (p : ℤ) = 3 * ((p : ℤ) / 3) + 1 := by omega
        rw [h1]; ring_nf; omega
      · have h1 : (p : ℤ) = 3 * ((p : ℤ) / 3) + 2 := by omega
        rw [h1]; ring_nf; omega
    obtain ⟨q, hq⟩ := hdvd3
    have hdiv : ((p : ℤ) ^ 2 - 1) / 3 = q := by rw [hq]; omega
    rw [hdiv] at hdvd
    obtain ⟨t, ht⟩ := hdvd
    have h1 : (p : ℤ) ∣ 1 := ⟨(p : ℤ) - 3 * t, by linarith⟩
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) h1
    omega
  · intro M _ p m α₁ α₅ hord hrel hndvd
    refine ⟨fun hm => hndvd (hm ▸ dvd_zero _), ?_⟩
    intro hp5
    rw [hp5, zero_add] at hrel
    exact hndvd ((hord m).mp hrel)
