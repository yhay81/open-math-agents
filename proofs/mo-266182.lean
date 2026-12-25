import OMAStatements.S_mo_266182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266182.main := by
  refine ⟨?_, by norm_num, by decide, ?_⟩
  · intro d₁ d₂
    rcases Int.even_or_odd d₁ with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨a * d₂ * (a + a + d₂ - 4), by ring⟩
    · rcases Int.even_or_odd d₂ with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨(2 * a + 1) * b * (2 * a + 1 + (b + b) - 4), by ring⟩
      · exact ⟨(2 * a + 1) * (2 * b + 1) * (a + b - 1), by ring⟩
  · intro d₁ d₂ h1 h2 hmul
    have hle1 : d₁ ≤ 3 := by nlinarith
    have hle2 : d₂ ≤ 3 := by nlinarith
    interval_cases d₁ <;> interval_cases d₂ <;> omega
