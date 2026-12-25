import OMAStatements.S_mo_432678
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432678.main := by
  constructor
  · intro A₁ A₂ B₁ B₂ _ _ _ _ f₁ f₂ ι₁ ι₂ hcomm hf₁ hι₂ x y hxy
    apply hf₁; apply hι₂
    calc ι₂ (f₁ x) = f₂ (ι₁ x) := (congrArg (fun f : A₁ →+ B₂ ↦ f x) hcomm).symm
      _ = f₂ (ι₁ y) := by rw [hxy]
      _ = ι₂ (f₁ y) := congrArg (fun f : A₁ →+ B₂ ↦ f y) hcomm
  · intro A B _ _ φ m k
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rw [← map_nsmul, ha, map_zero]
    · rintro ⟨d, rfl⟩ a ha
      rw [mul_nsmul, ha, nsmul_zero]
    · intro hm hinj a ha hφ
      exact hinj a ⟨m, hm, ha⟩ hφ
