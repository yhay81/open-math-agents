import OMAStatements.S_mo_368420
import Mathlib

open OMA.S_mo_368420

theorem OMA.solution : type_of% @OMA.S_mo_368420.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n
    refine ⟨?_, ?_⟩
    · unfold heisBracket
      by_cases h : m + n = 0
      · have h' : n + m = 0 := by linarith
        rw [if_pos h', if_pos h]
        linarith
      · have h' : n + m ≠ 0 := by intro h0; apply h; linarith
        rw [if_neg h', if_neg h, neg_zero]
    · simp [heisBracket]
  · intro z
    dsimp only
    have hne : (z : ℚ) + 1 / 2 ≠ 0 := by
      intro h0
      have h2 : (2 : ℚ) * (z : ℚ) + 1 = 0 := by linarith
      have h2Z : 2 * z + 1 = 0 := by exact_mod_cast h2
      omega
    exact ⟨hne, by simp only [heisBracket, add_neg_cancel, ↓reduceIte]; exact hne⟩
  · intro k A ι _ _ _ Q h1 hleib a b ha hb
    exact ⟨(screenSubalg Q h1 hleib).mul_mem ha hb,
      (screenSubalg Q h1 hleib).one_mem,
      (screenSubalg Q h1 hleib).add_mem ha hb⟩
  · intro n
    dsimp only
    exact ⟨by ring, by ring, by simp [ffDual]⟩
  · intro hV k hne
    simp only [ffDual]
    have hadd : -hV + (k + hV)⁻¹ + hV = (k + hV)⁻¹ := by ring
    rw [hadd, inv_inv]
    ring
