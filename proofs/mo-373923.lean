import OMAStatements.S_mo_373923
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373923.main) := by
  intro h
  have hlt : ((1 : ℕ) : ℕ∞) < (⊤ : Ideal ℚ).height := by
    rw [Ideal.height_top]
    exact WithTop.coe_lt_top 1
  rcases h ℚ ⊤ 1 hlt with ⟨P, hP, hht, _⟩
  have hbot : P = ⊥ := (Ideal.eq_bot_or_top P).resolve_right hP.ne_top
  rw [hbot, Ideal.height_bot] at hht
  simp at hht
