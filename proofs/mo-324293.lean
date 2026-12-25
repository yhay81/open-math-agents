import OMAStatements.S_mo_324293
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324293.main := by
  intro K C _ _ s t x hst
  constructor
  · intro Φ P hP hΦ hdiag
    refine ⟨P, hP, ?_⟩
    rw [← hdiag (s x)]
    simpa [hst] using hΦ x
  · intro _ _ heqv huniq
    have hfix : ∀ σ : K ≃ₐ[ℚ] K, σ (s x) = s x := by
      intro σ
      obtain ⟨z, hsz, htz⟩ := heqv σ x
      have hstz : s z = t z := by rw [hsz, htz, hst]
      rw [← hsz, huniq z hstz]
    have hmem : s x ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K)) :=
      fun σ => hfix σ.1
    rw [IsGalois.fixedField_top] at hmem
    exact IntermediateField.mem_bot.mp hmem
