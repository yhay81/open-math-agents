import OMAStatements.S_mo_72446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72446.main := by
  constructor
  · intro K _
    dsimp only
    intro t ht0 ht1
    have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
    have hinv1 : t⁻¹ - 1 ≠ 0 := by
      intro h0
      apply ht1
      have : t⁻¹ = 1 := sub_eq_zero.mp h0
      calc t = (t⁻¹)⁻¹ := (inv_inv t).symm
        _ = 1⁻¹ := by rw [this]
        _ = 1 := inv_one
    constructor
    · field_simp [ht0, ht1', h1t]
      ring
    · field_simp [ht0, ht1', hinv1]
      ring
  · intro R M _ _ _ _ _
    rw [IsDedekindDomain.flat_iff_torsion_eq_bot, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
