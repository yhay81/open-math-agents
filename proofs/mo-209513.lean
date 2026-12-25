import OMAStatements.S_mo_209513
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209513.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro P _ D₁ D₂ hd₁ ho₁ hd₂ ho₂
    refine ⟨?_, ?_⟩
    · intro p
      obtain ⟨q₁, hq₁p, hq₁D⟩ := hd₁ p
      obtain ⟨q₂, hq₂q₁, hq₂D⟩ := hd₂ q₁
      exact ⟨q₂, le_trans hq₂q₁ hq₁p, ho₁ q₁ q₂ hq₁D hq₂q₁, hq₂D⟩
    · rintro q r ⟨hq₁, hq₂⟩ hrq
      exact ⟨ho₁ q r hq₁ hrq, ho₂ q r hq₂ hrq⟩
  · intro α M N φ ψ hMN hiff
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hxM, hφx⟩
      exact ⟨x, hMN hxM, (hiff x hxM).mp hφx⟩
    · intro hN x hxM
      exact (hiff x hxM).mpr (hN x (hMN hxM))
  · intro ι φM φN φK
    refine ⟨?_, fun h1 h2 i => (h1 i).trans (h2 i)⟩
    constructor
    · intro h i; exact not_congr (h i)
    · intro h i
      have := not_congr (h i)
      simpa using this
