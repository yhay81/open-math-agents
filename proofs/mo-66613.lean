import OMAStatements.S_mo_66613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66613.main := by
  intro ε hε m
  let M : ℝ := 2 / ε
  let F : ℝ → ℝ := fun x => (ε / 2) * (1 + Real.sin (M * (x - 1 / 2)))
  let H : ℝ → ℝ := fun x => (4 * x * (1 - x)) ^ m * F x
  have hF : ContDiff ℝ ⊤ F := by
    dsimp only [F]
    fun_prop
  have hH : ContDiff ℝ ⊤ H := by
    dsimp only [H]
    fun_prop
  refine ⟨H, hH, ?_, ⟨F, hF, fun _ => rfl⟩, ?_⟩
  · intro x hx
    have hq0 : 0 ≤ 4 * x * (1 - x) := by nlinarith [hx.1, hx.2]
    have hq1 : 4 * x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
    have hp0 : 0 ≤ (4 * x * (1 - x)) ^ m := pow_nonneg hq0 m
    have hp1 : (4 * x * (1 - x)) ^ m ≤ 1 := pow_le_one₀ hq0 hq1
    have hsin1 := Real.neg_one_le_sin (M * (x - 1 / 2))
    have hsin2 := Real.sin_le_one (M * (x - 1 / 2))
    have hF0 : 0 ≤ F x := by dsimp only [F]; nlinarith
    have hF1 : F x ≤ ε := by dsimp only [F]; nlinarith
    constructor
    · exact mul_nonneg hp0 hF0
    · calc
        (4 * x * (1 - x)) ^ m * F x ≤ 1 * ε := mul_le_mul hp1 hF1 hF0 (by norm_num)
        _ = ε := one_mul ε
  · have hq_d : HasDerivAt (fun x : ℝ => 4 * x * (1 - x)) 0 (1 / 2) := by
      have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 (1 / 2) := by
        simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul 4
      have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 / 2) := by
        simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
      have h := h1.mul h2
      refine h.congr_deriv ?_
      norm_num
    have hp_d : HasDerivAt (fun x : ℝ => (4 * x * (1 - x)) ^ m) 0 (1 / 2) := by
      have h := (hasDerivAt_pow m (4 * (1 / 2 : ℝ) * (1 - 1 / 2))).comp (1 / 2) hq_d
      refine h.congr_deriv ?_
      ring
    have hlin : HasDerivAt (fun x : ℝ => M * (x - 1 / 2)) M (1 / 2) := by
      have h := (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)
      simpa using h.const_mul M
    have hsin_d : HasDerivAt (fun x : ℝ => Real.sin (M * (x - 1 / 2))) M (1 / 2) := by
      simpa using hlin.sin
    have hF_d : HasDerivAt F ((ε / 2) * M) (1 / 2) := by
      have h := (hsin_d.const_add 1).const_mul (ε / 2)
      simpa [F] using h
    have hH_d : HasDerivAt H 1 (1 / 2) := by
      have h := hp_d.mul hF_d
      refine h.congr_deriv ?_
      dsimp only [M]
      have h1 : 4 * (1 / 2 : ℝ) * (1 - 1 / 2) = 1 := by norm_num
      rw [h1, one_pow]
      field_simp [hε.ne']
      ring
    rw [hH_d.deriv]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      calc Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by norm_num
    linarith
