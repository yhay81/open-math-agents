import OMAStatements.S_mo_336389
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336389.main := by
  constructor
  · intro k e g hk he
    dsimp only
    omega
  · intro g₁ g₂
    exact ⟨by omega, by omega, by ring⟩
