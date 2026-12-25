import OMAStatements.S_mo_98400
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_98400.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w; unfold OMA.S_mo_98400.a2Form; ring
  · rintro ⟨a, b⟩
    unfold OMA.S_mo_98400.a2Form
    dsimp only
    have hsq : -2 * a * a + a * b + b * a - 2 * b * b = -(a - b) ^ 2 - a ^ 2 - b ^ 2 := by ring
    rw [hsq]
    constructor
    · nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
    · constructor
      · intro h0
        have ha : a = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
        have hb : b = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
        exact Prod.ext ha hb
      · rintro h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        norm_num
  · decide
  · decide
  · decide
  · decide
  · rintro ⟨a, b⟩
    unfold OMA.S_mo_98400.a2Form
    dsimp only
    constructor
    · intro h
      have hsq : (a - b) ^ 2 + a ^ 2 + b ^ 2 = 2 := by linarith
      have ha_lo : -1 ≤ a := by nlinarith [sq_nonneg (a - b), sq_nonneg b]
      have ha_hi : a ≤ 1 := by nlinarith [sq_nonneg (a - b), sq_nonneg b]
      have hb_lo : -1 ≤ b := by nlinarith [sq_nonneg (a - b), sq_nonneg a]
      have hb_hi : b ≤ 1 := by nlinarith [sq_nonneg (a - b), sq_nonneg a]
      interval_cases a <;> interval_cases b <;> simp_all
    · rintro (h | h | h | h | h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> norm_num
  · unfold OMA.S_mo_98400.a2Form OMA.S_mo_98400.bogomolovDisc
    norm_num
