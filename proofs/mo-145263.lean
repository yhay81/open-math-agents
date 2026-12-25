import OMAStatements.S_mo_145263
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145263.main := by
  intro p q hp hq hp3 hpq hcons
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have heven : 2 ∣ p + q := by
    rcases hp_odd with ⟨a, rfl⟩
    rcases hq_odd with ⟨b, rfl⟩
    exact ⟨a + b + 1, by ring⟩
  rcases heven with ⟨m, hm⟩
  have hpm : p < m := by omega
  have hmq : m < q := by omega
  have hm_not_prime : ¬ m.Prime := hcons m hpm hmq
  have hm_gt1 : 1 < m := by omega
  have hm_ne0 : m ≠ 0 := by omega
  have hm_len : 2 ≤ m.primeFactorsList.length := by
    by_contra hlt
    have hle1 : m.primeFactorsList.length ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have := List.eq_nil_of_length_eq_zero h0
      have hprod := Nat.prod_primeFactorsList hm_ne0
      rw [this, List.prod_nil] at hprod
      omega
    · rcases List.length_eq_one_iff.mp h1 with ⟨r, hr⟩
      have hprod := Nat.prod_primeFactorsList hm_ne0
      rw [hr, List.prod_singleton] at hprod
      have hrp : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hr]; simp)
      rw [← hprod] at hm_not_prime
      exact hm_not_prime hrp
  have hperm := Nat.perm_primeFactorsList_mul (by norm_num : (2 : ℕ) ≠ 0) hm_ne0
  rw [hm, hperm.length_eq, List.length_append, Nat.primeFactorsList_prime Nat.prime_two]
  simp only [List.length_singleton]
  omega
