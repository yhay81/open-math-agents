import OMAStatements.S_mo_225699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225699.main := by
  intro p hp hp7
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hodd with ⟨k, rfl⟩
  have hk : 3 ≤ k := by omega
  have hdiv : (2 * k + 1 - 3) / 2 = k - 1 := by omega
  have hsub : 2 * k + 1 - 3 = 2 * k - 2 := by omega
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by omega, ?_⟩
  rw [hdiv, hsub]
  have hpow1 : ((2 : ℤ) ^ (k - 1)) ^ 2 = (2 : ℤ) ^ (2 * k - 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have hpow2 : (2 : ℤ) ^ (2 * k + 1) = 8 * (2 : ℤ) ^ (2 * k - 2) := by
    rw [show 2 * k + 1 = 3 + (2 * k - 2) by omega, pow_add]
    norm_num
  simp only [one_pow, mul_one]
  rw [mul_pow, hpow1, hpow2]
  ring
