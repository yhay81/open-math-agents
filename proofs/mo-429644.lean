import OMAStatements.S_mo_429644
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429644.main := by
  constructor
  · intro F P H _ _ _ _ _ c₁
    dsimp only
    let W : Submodule F H := Submodule.span F (Set.range c₁)
    have hsat : ∀ c : H, (∃ N : ℕ, 1 ≤ N ∧ N • c ∈ W) ↔ c ∈ W := by
      intro c
      constructor
      · rintro ⟨N, hN, hmem⟩
        have hN_ne : (N : F) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        have hsmul : (N : F)⁻¹ • ((N : F) • c) ∈ W := by
          have : (N : F) • c = N • c := Nat.cast_smul_eq_nsmul F N c
          rw [this]
          exact Submodule.smul_mem W (N : F)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hN_ne, one_smul] at hsmul
      · intro hc; exact ⟨1, le_rfl, by simpa using hc⟩
    exact ⟨hsat, fun c ⟨N, hN, hrange⟩ ↦ (hsat c).mp ⟨N, hN, Submodule.subset_span hrange⟩⟩
  · intro P H _ _ _ c₁ p ⟨n, hn, hp⟩
    have h0 : (n : ℚ) • c₁ p = 0 := by
      rw [Nat.cast_smul_eq_nsmul ℚ n (c₁ p), ← map_nsmul, hp, map_zero]
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact (smul_eq_zero.mp h0).resolve_left hn_ne
