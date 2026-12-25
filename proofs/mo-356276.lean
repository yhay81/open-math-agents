import OMAStatements.S_mo_356276
import Mathlib

open OMA.S_mo_356276

theorem OMA.solution : type_of% @OMA.S_mo_356276.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G A _ _ s hmulL hmulR halt a b
    have h1L : s 1 a = 0 := by
      have h := hmulL 1 1 a
      rw [one_mul] at h
      simpa using h.symm
    have h1R : s a 1 = 0 := by
      have h := hmulR a 1 1
      rw [one_mul] at h
      simpa using h.symm
    have hinvL : s a⁻¹ b = -s a b := by
      have h := hmulL a⁻¹ a b
      rw [inv_mul_cancel] at h
      have h0 : s 1 b = 0 := by
        have hb := hmulL 1 1 b
        rw [one_mul] at hb
        simpa using hb.symm
      rw [h0] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hinvR : s a b⁻¹ = -s a b := by
      have h := hmulR a b⁻¹ b
      rw [inv_mul_cancel, h1R] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hskew : s a b = -s b a := by
      have h := halt (a * b)
      rw [hmulL, hmulR, hmulR, halt a, halt b, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    exact ⟨h1L, h1R, hinvL, hinvR, hskew⟩
  · intro G _ v f g
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [map_mul, map_zpow, map_zpow]
      have hadd : Multiplicative.toAdd (v f ^ Multiplicative.toAdd (v g) *
          v g ^ (-Multiplicative.toAdd (v f))) = 0 := by
        rw [toAdd_mul, toAdd_zpow, toAdd_zpow]
        ring
      calc v f ^ Multiplicative.toAdd (v g) * v g ^ (-Multiplicative.toAdd (v f))
          = Multiplicative.ofAdd (Multiplicative.toAdd (v f ^ Multiplicative.toAdd (v g) *
              v g ^ (-Multiplicative.toAdd (v f)))) := rfl
        _ = Multiplicative.ofAdd 0 := by rw [hadd]
        _ = 1 := ofAdd_zero
    · rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, neg_neg, mul_comm]
  · intro a₁ a₂ b₁ b₂ da₁ da₂ db₁ db₂
    exact ⟨by unfold regForm; ring, by unfold regForm; ring,
      by unfold regForm; ring, by unfold regForm; ring⟩
