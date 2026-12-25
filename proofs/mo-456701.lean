import OMAStatements.S_mo_456701
import Mathlib

open OMA.S_mo_456701

private lemma check_B (ℓ m : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 2) (hm : m ∈ Finset.range 13) :
    B (ℓ + 2 * m + 2) ℓ = (ℓ + 2 * m) ^ 2 * B (ℓ + 2 * m) ℓ ∧ 0 < B (ℓ + 2 * m) ℓ := by
  rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
  have hm' : m < 13 := Finset.mem_range.mp hm
  interval_cases ℓ <;> interval_cases m <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_456701.main := by
  intro ℓ hℓ m hm
  obtain ⟨heq, hpos⟩ := check_B ℓ m hℓ hm
  have hne : (B (ℓ + 2 * m) ℓ : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [div_eq_iff hne]
  exact_mod_cast heq
