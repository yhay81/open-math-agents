import OMAStatements.S_mo_307632
import Mathlib

open OMA.S_mo_307632 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_307632.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Kalg Ktop CH H _ _ _ _ c ι chAlg chTop hsq
    have hmem : ∀ α : H, α ∈ Set.range ι ↔ chTop.symm α ∈ Set.range c := fun α => by
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨chAlg.symm z, ?_⟩
        apply chTop.injective
        rw [chTop.apply_symm_apply, ← hsq, chAlg.apply_symm_apply]
      · rintro ⟨x, hx⟩
        refine ⟨chAlg x, ?_⟩
        rw [hsq, hx, chTop.apply_symm_apply]
    refine ⟨hmem, fun Hdg => ?_⟩
    constructor
    · intro hsub _ ⟨α, hα, heq⟩
      rw [← heq]
      exact (hmem α).mp (hsub hα)
    · intro hsub α hα
      exact (hmem α).mpr (hsub ⟨α, hα, rfl⟩)
  · intro r₁ r₂ c₁ c₁' c₂ c₂'
    unfold chDeg2
    have h2 : (c₁ + c₁') ^ 2 / 2 - (c₂ + c₂' + c₁ * c₁') =
        (c₁ ^ 2 / 2 - c₂) + (c₁' ^ 2 / 2 - c₂') := by ring
    rw [h2]
    simp only [map_add]
    ring
  · intro a b
    dsimp only
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [chDeg2, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, Finset.Nat.sum_antidiagonal_succ] <;>
      ring
  · intro g r₁ d₁ r₂ d₂ d
    exact ⟨by ring, by ring⟩
