import OMAStatements.S_mo_412640
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ => -Real.cos (x + t)) (Real.sin (x + y)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => x + t) 1 y := by
      simpa using (hasDerivAt_id y).const_add x
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (x + t)) (-Real.sin (x + y) * 1) y :=
      (Real.hasDerivAt_cos (x + y)).comp y h1
    simpa using h2.fun_neg
  have hint : IntervalIntegrable (fun y : ℝ => Real.sin (x + y)) MeasureTheory.volume 0 L :=
    (Real.continuous_sin.comp (continuous_const.add continuous_id)).intervalIntegrable 0 L
  have hval : (∫ y : ℝ in 0..L, Real.sin (x + y)) = Real.cos x - Real.cos (x + L) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp; ring
  rw [hval, abs_div, abs_of_pos hL]
  refine div_le_div_of_nonneg_right ?_ hL.le
  calc |Real.cos x - Real.cos (x + L)|
      ≤ |Real.cos x| + |Real.cos (x + L)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    _ = 2 := by norm_num
