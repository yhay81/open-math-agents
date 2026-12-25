import OMAStatements.S_mse_3385196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k hk
  have hSpos : (0 : ℚ) < S := by exact_mod_cast hS
  have hSne : (S : ℚ) ≠ 0 := ne_of_gt hSpos
  have hden : (1 : ℚ) + 2 * S ≠ 0 := by positivity
  simp only [OMA.S_mse_3385196.similarity, Nat.gcd_one_left, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat] at hk
  have hsimp : (S : ℚ) / ((1 + 2 * (S : ℚ)) * 1 / (2 * 1 * (2 * (S : ℚ)))) =
      4 * (S : ℚ) ^ 2 / (1 + 2 * (S : ℚ)) := by
    field_simp [hSne, hden]; ring
  rw [hsimp, div_eq_iff hden] at hk
  have hnat : 4 * S ^ 2 = k * (1 + 2 * S) := by exact_mod_cast hk
  have hdvd : (2 * S + 1) ∣ 4 * S ^ 2 := ⟨k, by linarith⟩
  have hcop : Nat.Coprime (2 * S + 1) (2 * S) := by
    rw [show 2 * S + 1 = 2 * S + 1 from rfl]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hsq : (2 * S + 1) ∣ (2 * S) ^ 2 := by
    convert hdvd using 1; ring
  have h1 : (2 * S + 1) ∣ 1 :=
    Nat.Coprime.dvd_of_dvd_mul_left (hcop.pow_right 2) (by rwa [mul_one])
  have hle : 2 * S + 1 ≤ 1 := Nat.le_of_dvd (by decide) h1
  omega
