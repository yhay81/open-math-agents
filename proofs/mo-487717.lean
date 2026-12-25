import OMAStatements.S_mo_487717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487717.main := by
  intro H V _ _ _ _ _ R
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hne : ((0 : H), v) ≠ ((0 : H), (0 : V)) := fun heq => hv (congrArg Prod.snd heq)
    have hpos := h 0 v hne
    rw [inner_zero_left, zero_add] at hpos
    have hv_pos : 0 < @inner ℝ V _ v v := real_inner_self_pos.2 hv
    nlinarith
  · intro hR ξ η hne
    have hξ : 0 ≤ @inner ℝ H _ ξ ξ := real_inner_self_nonneg
    have hη : 0 ≤ @inner ℝ V _ η η := real_inner_self_nonneg
    by_cases hη0 : η = 0
    · subst hη0
      have hξ0 : ξ ≠ 0 := fun h => hne (Prod.ext h rfl)
      have hpos : 0 < @inner ℝ H _ ξ ξ := real_inner_self_pos.2 hξ0
      rw [inner_zero_left, mul_zero, add_zero]
      exact hpos
    · have hpos : 0 < @inner ℝ V _ η η := real_inner_self_pos.2 hη0
      nlinarith
