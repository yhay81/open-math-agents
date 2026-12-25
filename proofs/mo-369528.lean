import OMAStatements.S_mo_369528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369528.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B _ _ α f IsProj hlc ⟨b₀, hb₀⟩ b
    have heq : f b = f b₀ := hlc.apply_eq_of_preconnectedSpace b b₀
    rw [heq]
    exact hb₀
  · intro V _ _ L K hcone
    constructor
    · rintro ⟨v, hvK, n, hn, hnvL⟩
      exact ⟨(n : ℝ) • v, hcone n hn v hvK, hnvL⟩
    · rintro ⟨w, hwK, hwL⟩
      exact ⟨w, hwK, 1, by norm_num, by simpa using hwL⟩
  · intro V _ _ K h0
    have hsqrt : ∀ a b : ℤ, (a : ℝ) + Real.sqrt 2 * (b : ℝ) = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      by_cases hb : b = 0
      · subst hb
        simp at hab
        exact ⟨hab, rfl⟩
      · exfalso
        have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
        have hrat : Real.sqrt 2 = ((-a : ℚ) / (b : ℚ) : ℚ) := by
          push_cast
          field_simp [hbR]
          linarith
        exact irrational_sqrt_two ⟨(-a : ℚ) / (b : ℚ), hrat.symm⟩
    refine ⟨?_, hsqrt, ?_⟩
    · intro v hv hmem
      have hv0 : v = 0 := hmem
      exact h0 (hv0 ▸ hv)
    · intro a b hab hne
      rcases hsqrt a b hab with ⟨rfl, rfl⟩
      exact hne rfl
  · intro V V' _ _ _ _ L L' K K' push hL hK hempty w hwK hwL
    exact hempty (push w) (hK w hwK) (hL w hwL)
