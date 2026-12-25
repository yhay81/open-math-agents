import OMAStatements.S_mo_375571
import Mathlib

open OMA.S_mo_375571 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_375571.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x => ⟨1, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨q, rfl⟩
      refine ⟨q⁻¹, ?_⟩
      simp
    · rintro x y z ⟨q1, rfl⟩ ⟨q2, rfl⟩
      refine ⟨q1 * q2, ?_⟩
      simp [← mul_assoc, Rat.cast_mul]
  · intro n M A B hA hB
    refine ⟨Units.mk0 (A.det * B.det) (mul_ne_zero hA hB), ?_⟩
    rw [Matrix.det_mul, Matrix.det_mul]
    have hAdet : (A.map ⇑(Rat.castHom ℝ)).det = (A.det : ℝ) := by
      simpa [RingHom.mapMatrix_apply] using ((Rat.castHom ℝ).map_det A).symm
    have hBdet : (B.map ⇑(Rat.castHom ℝ)).det = (B.det : ℝ) := by
      simpa [RingHom.mapMatrix_apply] using ((Rat.castHom ℝ).map_det B).symm
    change (A.map ⇑(Rat.castHom ℝ)).det * M.det * (B.map ⇑(Rat.castHom ℝ)).det =
      ((Units.mk0 (A.det * B.det) (mul_ne_zero hA hB) : ℚ) : ℝ) * M.det
    rw [hAdet, hBdet]
    simp only [Units.val_mk0, Rat.cast_mul]
    ring
  · rintro L₁ L₂ R₁ R₂ ⟨q1, rfl⟩ ⟨q2, rfl⟩ hR2
    refine ⟨q1 * q2⁻¹, ?_⟩
    have hq2 : ((q2 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast q2.ne_zero
    push_cast
    field_simp
  · intro K _ s₀ r₁ r₂ g₁ g₂ hg1 hg2 heq
    have hlin_ne : (X - C s₀ : Polynomial K) ≠ 0 := X_sub_C_ne_zero s₀
    have hcancel : ∀ a b : ℕ, ∀ p q : Polynomial K,
        p.eval s₀ ≠ 0 → (X - C s₀) ^ a * p = (X - C s₀) ^ b * q → b ≤ a →
        (X - C s₀) ^ (a - b) * p = q := fun a b p q _ h hle => by
      have hsplit : (X - C s₀) ^ b * ((X - C s₀) ^ (a - b) * p) = (X - C s₀) ^ b * q := by
        rw [← mul_assoc, ← pow_add, show b + (a - b) = a by omega]
        exact h
      exact mul_left_cancel₀ (pow_ne_zero b hlin_ne) hsplit
    have hr : r₁ = r₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := hcancel r₂ r₁ g₂ g₁ hg2 heq.symm (le_of_lt hlt)
        have hev := congrArg (Polynomial.eval s₀) h
        simp [zero_pow (show r₂ - r₁ ≠ 0 by omega)] at hev
        exact hg1 hev.symm
      · have h := hcancel r₁ r₂ g₁ g₂ hg1 heq (le_of_lt hgt)
        have hev := congrArg (Polynomial.eval s₀) h
        simp [zero_pow (show r₁ - r₂ ≠ 0 by omega)] at hev
        exact hg2 hev.symm
    subst hr
    have hg : g₁ = g₂ := mul_left_cancel₀ (pow_ne_zero r₁ hlin_ne) heq
    exact ⟨rfl, congrArg (Polynomial.eval s₀) hg⟩
  · intro K _ m n A B C
    exact Matrix.det_fromBlocks_zero₂₁ A C B
