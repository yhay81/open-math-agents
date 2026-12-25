import OMAStatements.S_mo_14755
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_14755.main := by
  constructor
  · intro ι X G _ z
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n i x; simp
    · intro n i j x
      rw [← inv_zpow, mul_inv_rev, inv_inv]
    · intro n i j k x
      rw [← mul_zpow]
      congr 1; group
    · intro m n i j x
      exact zpow_add _ m n
  · intro n
    constructor
    · rintro ⟨k, rfl⟩ x
      rw [show k + k = 2 * k by ring, zpow_mul, zpow_two]
      exact zpow_pos (mul_self_pos.mpr x.ne_zero) k
    · rintro ⟨k, rfl⟩
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul, zpow_two]
      norm_num
