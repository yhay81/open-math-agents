import OMAStatements.S_mo_479065
import Mathlib

open OMA.S_mo_479065

theorem OMA.solution : type_of% @OMA.S_mo_479065.main := by
  intro p n hp hpn
  constructor
  · rintro ⟨j, _, hj, _⟩; omega
  · intro hmod
    refine ⟨n / 2, Nat.div_le_self n 2, by omega, ?_⟩
    have hn_lt : n < p := by omega
    intro hdvd
    have hfac_dvd : p ∣ n.factorial := by
      have h1 : n.choose (n / 2) * (n / 2).factorial * (n - n / 2).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self n 2)
      rw [← h1]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    exact (hp.dvd_factorial.mp hfac_dvd).not_gt hn_lt
