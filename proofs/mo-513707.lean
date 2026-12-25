import OMAStatements.S_mo_513707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hb : b = 0 := by
    have h0 : (2 : ℤ) • (a - (2 : ℤ) • b + c) - ((2 : ℤ) • a - (3 : ℤ) • b + (2 : ℤ) • c) = 0 := by
      rw [h₇, h₆, smul_zero, sub_zero]
    have hneg : -b = 0 := by
      calc -b = (2 : ℤ) • (a - (2 : ℤ) • b + c) - ((2 : ℤ) • a - (3 : ℤ) • b + (2 : ℤ) • c) := by
              module
        _ = 0 := h0
    exact neg_eq_zero.mp hneg
  have ha : a = 0 := by
    rw [hb, add_zero] at h₁
    exact neg_eq_zero.mp h₁
  have hc : c = 0 := by
    simpa [ha, hb] using h₇
  have hd : d = 0 := by
    simpa [hb, hc] using h₂
  exact ⟨ha, hb, hc, hd⟩
