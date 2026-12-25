import OMAStatements.S_mo_160467
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_160467.main := by
  intro α β i j hα hβ hi hj hij
  constructor
  · ring
  · have hlin : α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
        (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1) := by ring
    rw [hlin]
    set u₁ := α ^ i - 1
    set v₁ := β ^ i - 1
    set u₂ := α ^ j - 1
    set v₂ := β ^ j - 1
    constructor
    · intro hdet
      by_cases h1 : u₁ ≠ 0 ∨ v₁ ≠ 0
      · rcases h1 with hu1 | hv1
        · refine ⟨-v₁, u₁, Or.inr hu1, ?_, ?_⟩
          · dsimp only [u₁, v₁]; ring
          · linear_combination hdet
        · refine ⟨-v₁, u₁, Or.inl (neg_ne_zero.mpr hv1), ?_, ?_⟩
          · dsimp only [u₁, v₁]; ring
          · linear_combination hdet
      · push Not at h1
        by_cases h2 : u₂ ≠ 0 ∨ v₂ ≠ 0
        · rcases h2 with hu2 | hv2
          · refine ⟨-v₂, u₂, Or.inr hu2, ?_, ?_⟩
            · simp [u₁, v₁] at h1; linear_combination h1.1 * (-v₂) + h1.2 * u₂
            · dsimp only [u₂, v₂]; ring
          · refine ⟨-v₂, u₂, Or.inl (neg_ne_zero.mpr hv2), ?_, ?_⟩
            · simp [u₁, v₁] at h1; linear_combination h1.1 * (-v₂) + h1.2 * u₂
            · dsimp only [u₂, v₂]; ring
        · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
          · push Not at h2; linear_combination h1.1
          · push Not at h2; linear_combination h2.1
    · rintro ⟨c₁, c₂, hc, he1, he2⟩
      have h1 : c₁ * u₁ + c₂ * v₁ = 0 := by linear_combination he1
      have h2 : c₁ * u₂ + c₂ * v₂ = 0 := by linear_combination he2
      rcases hc with hc1 | hc2
      · have h0 : c₁ * (u₁ * v₂ - v₁ * u₂) = 0 := by linear_combination v₂ * h1 - v₁ * h2
        exact (mul_eq_zero.mp h0).resolve_left hc1
      · have h0 : c₂ * (u₁ * v₂ - v₁ * u₂) = 0 := by linear_combination u₁ * h2 - u₂ * h1
        exact (mul_eq_zero.mp h0).resolve_left hc2
