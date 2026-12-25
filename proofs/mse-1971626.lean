import OMAStatements.S_mse_1971626
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn huniq
  by_contra h4
  have hmod : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h1 | h2 | h3
  · have hodd : Nat.Coprime 2 n := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    have hphi : (2 * n).totient = n.totient := by
      rw [Nat.totient_mul hodd, Nat.totient_two, one_mul]
    have := huniq (2 * n) hphi
    omega
  · set m := n / 2
    have hn_eq : n = 2 * m := by omega
    have hodd : Nat.Coprime 2 m := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    have hphi : m.totient = n.totient := by
      rw [hn_eq, Nat.totient_mul hodd, Nat.totient_two, one_mul]
    have := huniq m hphi
    omega
  · have hodd : Nat.Coprime 2 n := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    have hphi : (2 * n).totient = n.totient := by
      rw [Nat.totient_mul hodd, Nat.totient_two, one_mul]
    have := huniq (2 * n) hphi
    omega
