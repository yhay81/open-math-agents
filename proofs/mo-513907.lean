import OMAStatements.S_mo_513907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513907.main := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro g hg
  dsimp only
  have h2g : (2 : ℤ) ^ g = 2 * 2 ^ (g - 1) := by
    have : g = (g - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have h4g : (4 : ℤ) ^ g = (2 ^ g) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  constructor
  · rw [h4g]
    calc (2 : ℤ) ^ (g - 1) * (2 ^ g + 1) + 2 ^ (g - 1) * (2 ^ g - 1)
        = (2 * 2 ^ (g - 1)) * 2 ^ g := by ring
      _ = (2 ^ g) ^ 2 := by rw [← h2g]; ring
  · calc (2 : ℤ) ^ (g - 1) * (2 ^ g + 1) - 2 ^ (g - 1) * (2 ^ g - 1)
        = 2 * 2 ^ (g - 1) := by ring
      _ = 2 ^ g := h2g.symm
