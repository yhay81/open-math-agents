import OMAStatements.S_mo_289796
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_289796.main := by
  intro M _ μ _ f e K_g hμ hK hfi hf2i hcw
  dsimp only
  set A : ℝ := (μ Set.univ).toReal with hA_def
  set c : ℝ := 2 * Real.pi * (e : ℝ) / A with hc_def
  have hA_pos : 0 < A := by
    rw [hA_def]
    exact ENNReal.toReal_pos hμ (MeasureTheory.measure_ne_top μ Set.univ)
  have hint_const : MeasureTheory.Integrable (fun _ : M => c ^ 2) μ :=
    MeasureTheory.integrable_const _
  have hint_mid : MeasureTheory.Integrable (fun x : M => 2 * c * f x) μ :=
    hfi.const_mul (2 * c)
  have hint_sub : MeasureTheory.Integrable (fun x : M => (f x) ^ 2 - 2 * c * f x) μ :=
    hf2i.sub hint_mid
  have hint_sq : MeasureTheory.Integrable (fun x : M => (f x - c) ^ 2) μ := by
    have h1 : (fun x : M => (f x - c) ^ 2) = fun x => (f x) ^ 2 - 2 * c * f x + c ^ 2 := by
      ext x; ring
    rw [h1]
    exact hint_sub.add hint_const
  have hident : ∫ x, (f x - c) ^ 2 ∂μ =
      (∫ x, (f x) ^ 2 ∂μ) - (2 * Real.pi * (e : ℝ)) ^ 2 / A := by
    have h1 : (fun x : M => (f x - c) ^ 2) = fun x => (f x) ^ 2 - 2 * c * f x + c ^ 2 := by
      ext x; ring
    rw [h1, MeasureTheory.integral_add hint_sub hint_const,
      MeasureTheory.integral_sub hf2i hint_mid,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const, smul_eq_mul,
      MeasureTheory.Measure.real_def, hcw, ← hA_def, hc_def]
    field_simp [hA_pos.ne']
    ring
  have hnonneg : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
  refine ⟨by linarith, ?_, ?_⟩
  · constructor
    · intro heq
      have hzero : ∫ x, (f x - c) ^ 2 ∂μ = 0 := by linarith
      have hae : (fun x : M => (f x - c) ^ 2) =ᵐ[μ] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint_sq).mp hzero
      filter_upwards [hae] with x hx
      have hsub : f x - c = 0 := sq_eq_zero_iff.mp hx
      linarith
    · intro hae
      have hae0 : (fun x : M => (f x - c) ^ 2) =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hae] with x hx
        simp [hx]
      have hzero : ∫ x, (f x - c) ^ 2 ∂μ = 0 := by
        rw [MeasureTheory.integral_congr_ae hae0, MeasureTheory.integral_zero]
      linarith
  · intro hgb
    have hpi : 0 < Real.pi := Real.pi_pos
    have hceq : c = K_g * ((e : ℝ) / 2) := by
      rw [hc_def]
      have hAeq : A = 4 * Real.pi / K_g := by
        field_simp [hK.ne']
        linarith
      rw [hAeq]
      field_simp [hK.ne', hpi.ne']
      ring
    rw [hceq, abs_mul, abs_of_pos hK, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor
    · intro h
      have h1 : |(e : ℝ)| / 2 = 1 := by
        have hmul : K_g * (|(e : ℝ)| / 2) = K_g * 1 := by linarith
        exact mul_left_cancel₀ hK.ne' hmul
      have h2 : |(e : ℝ)| = 2 := by linarith
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp h2 with hpos | hneg
      · left; exact_mod_cast hpos
      · right; exact_mod_cast hneg
    · rintro (rfl | rfl) <;> norm_num
