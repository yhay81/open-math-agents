import OMAStatements.S_mo_281236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_281236.main := by
  intro F W _ _ _ _ one I Δ hI1 hker
  have hΔ1 : Δ one = 0 := (hker one).mpr ⟨1, by simp⟩
  have hconst_inj : ∀ c₁ c₂ : ℝ, c₁ • one = c₂ • one → c₁ = c₂ := fun c₁ c₂ h ↦ by
    have := congrArg I h
    simpa [map_smul, hI1] using this
  refine ⟨?_, ?_, ?_⟩
  · intro g₁ g₂ hΔ
    obtain ⟨c, hc⟩ := (hker (g₁ - g₂)).mp (by rw [map_sub, hΔ, sub_self])
    exact ⟨c, hc, fun c' hc' ↦ hconst_inj c' c (hc'.symm.trans hc)⟩
  · intro g₁ g₂ hΔ h1 h2
    obtain ⟨c, hc⟩ := (hker (g₁ - g₂)).mp (by rw [map_sub, hΔ, sub_self])
    have hc0 : c = 0 := by
      have := congrArg I hc
      simp [map_sub, map_smul, h1, h2, hI1] at this
      linarith
    exact sub_eq_zero.mp (by rw [hc, hc0, zero_smul])
  · intro g
    refine ⟨I g, ⟨?_, ?_⟩, ?_⟩
    · rw [map_sub, map_smul, hΔ1, smul_zero, sub_zero]
    · rw [map_sub, map_smul, hI1, smul_eq_mul, mul_one, sub_self]
    · intro c ⟨_, hIc⟩
      rw [map_sub, map_smul, hI1, smul_eq_mul, mul_one] at hIc
      linarith
