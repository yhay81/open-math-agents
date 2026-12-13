import OMAStatements.S_mo_270449
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_270449

private theorem areaSq_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : 0 ≤ areaSq x y := by
  unfold areaSq
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hcs := abs_real_inner_le_norm x y
  have hsq : (inner ℝ x y) ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    nlinarith [abs_nonneg (inner ℝ x y), sq_abs (inner ℝ x y),
      norm_nonneg x, norm_nonneg y]
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_270449.main := by
  intro TP TF V _ _ _ _ _ _ R_P R_F X Y vBracket hXX hYY hXY
  have hPA : prodAreaSq X Y = 1 := by
    unfold prodAreaSq
    rw [hXX, hYY, hXY]
    norm_num
  have hX1 : 0 ≤ inner ℝ X.1 X.1 := real_inner_self_nonneg
  have hX2 : 0 ≤ inner ℝ X.2 X.2 := real_inner_self_nonneg
  have hY1 : 0 ≤ inner ℝ Y.1 Y.1 := real_inner_self_nonneg
  have hY2 : 0 ≤ inner ℝ Y.2 Y.2 := real_inner_self_nonneg
  have hX1_le : inner ℝ X.1 X.1 ≤ 1 := by unfold prodInner at hXX; linarith
  have hX2_le : inner ℝ X.2 X.2 ≤ 1 := by unfold prodInner at hXX; linarith
  have hY1_le : inner ℝ Y.1 Y.1 ≤ 1 := by unfold prodInner at hYY; linarith
  have hY2_le : inner ℝ Y.2 Y.2 ≤ 1 := by unfold prodInner at hYY; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨areaSq_nonneg X.1 Y.1, ?_, areaSq_nonneg X.2 Y.2, ?_⟩
    · unfold areaSq
      nlinarith [sq_nonneg (inner ℝ X.1 Y.1)]
    · unfold areaSq
      nlinarith [sq_nonneg (inner ℝ X.2 Y.2)]
  · intro hA1 hA2
    unfold assocSecCurv secCurv
    rw [hPA, div_one, mul_div_cancel₀ _ hA1, mul_div_cancel₀ _ hA2]
  · intro hRF hA1
    have heq : assocSecCurv R_P R_F X Y vBracket =
        areaSq X.1 Y.1 * secCurv R_P X.1 Y.1 + (3 / 4 : ℝ) * ‖vBracket‖ ^ 2 := by
      unfold assocSecCurv secCurv
      rw [hPA, div_one, hRF, add_zero, mul_div_cancel₀ _ hA1]
    refine ⟨heq, ?_⟩
    rw [heq]
    have hnn : 0 ≤ (3 / 4 : ℝ) * ‖vBracket‖ ^ 2 := by positivity
    linarith
  · intro hX20 hY20 hRF0
    have hXX1 : inner ℝ X.1 X.1 = 1 := by
      unfold prodInner at hXX
      rw [hX20, inner_zero_right, add_zero] at hXX
      exact hXX
    have hYY1 : inner ℝ Y.1 Y.1 = 1 := by
      unfold prodInner at hYY
      rw [hY20, inner_zero_right, add_zero] at hYY
      exact hYY
    have hXY1 : inner ℝ X.1 Y.1 = 0 := by
      unfold prodInner at hXY
      rw [hX20, hY20, inner_zero_right, add_zero] at hXY
      exact hXY
    have hA1 : areaSq X.1 Y.1 = 1 := by
      unfold areaSq
      rw [hXX1, hYY1, hXY1]
      norm_num
    have heq : assocSecCurv R_P R_F X Y vBracket =
        secCurv R_P X.1 Y.1 + (3 / 4 : ℝ) * ‖vBracket‖ ^ 2 := by
      unfold assocSecCurv secCurv
      rw [hPA, hA1, div_one, div_one, hX20, hY20, hRF0, add_zero]
    refine ⟨hA1, heq, ?_, ?_⟩
    · rw [heq]
      have hnn : 0 ≤ (3 / 4 : ℝ) * ‖vBracket‖ ^ 2 := by positivity
      linarith
    · rw [heq]
      constructor
      · intro hlt h0
        rw [h0, norm_zero] at hlt
        norm_num at hlt
      · intro hne
        have hpos : 0 < ‖vBracket‖ := norm_pos_iff.mpr hne
        have hpos2 : 0 < (3 / 4 : ℝ) * ‖vBracket‖ ^ 2 := by positivity
        linarith
