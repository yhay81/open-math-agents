import OMAStatements.S_mo_36738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hp_min : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
  constructor
  · rintro (hp | ⟨a, b, ha, hb, rfl⟩)
    · left
      rw [hp.minFac_eq, Nat.div_self hp.pos]
    · right
      have hm_le : (a * b).minFac ≤ a := Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b)
      have hm_le_b : (a * b).minFac ≤ b := Nat.minFac_le_of_dvd hb.two_le (dvd_mul_left b a)
      have hmin_dvd : (a * b).minFac ∣ a ∨ (a * b).minFac ∣ b := hp_min.dvd_mul.mp hdvd
      rcases hmin_dvd with hda | hdb
      · have heq : (a * b).minFac = a := (Nat.prime_dvd_prime_iff_eq hp_min ha).mp hda
        rw [heq, Nat.mul_div_cancel_left b ha.pos]; exact hb
      · have heq : (a * b).minFac = b := (Nat.prime_dvd_prime_iff_eq hp_min hb).mp hdb
        rw [heq, Nat.mul_div_cancel a hb.pos]; exact ha
  · rintro (h1 | hq)
    · left
      rw [h1, mul_one] at hmul
      exact hmul ▸ hp_min
    · right
      exact ⟨n.minFac, n / n.minFac, hp_min, hq, hmul.symm⟩
