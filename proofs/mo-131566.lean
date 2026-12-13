import OMAStatements.S_mo_131566
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.P_mo_131566

open MeasureTheory ProbabilityTheory

private lemma gaussian1d_integral {τ : ℝ} (hτ : 0 < τ) :
    ∫ t : ℝ, (Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-(t ^ 2) / (4 * τ)) = 1 := by
  set v : NNReal := Real.toNNReal (2 * τ)
  have hv_val : (v : ℝ) = 2 * τ := by simp [v, show (0 : ℝ) ≤ 2 * τ by linarith]
  have hv0 : v ≠ 0 := by
    intro h; rw [h] at hv_val; simp at hv_val; linarith
  have hpdf : (fun t : ℝ => (Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-(t ^ 2) / (4 * τ))) =
      gaussianPDFReal 0 v := by
    ext t
    simp only [gaussianPDFReal, hv_val, sub_zero]
    have h1 : 2 * Real.pi * (2 * τ) = 4 * Real.pi * τ := by ring
    have h2 : -(t ^ 2) / (2 * (2 * τ)) = -(t ^ 2) / (4 * τ) := by ring
    rw [h1, h2]
  rw [hpdf]
  exact integral_gaussianPDFReal_eq_one 0 hv0

private lemma gaussian1d_sq_integral {τ : ℝ} (hτ : 0 < τ) :
    ∫ t : ℝ, (t ^ 2 / (4 * τ)) *
      ((Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-(t ^ 2) / (4 * τ))) = 1 / 2 := by
  set v : NNReal := Real.toNNReal (2 * τ)
  have hv_val : (v : ℝ) = 2 * τ := by simp [v, show (0 : ℝ) ≤ 2 * τ by linarith]
  have hv0 : v ≠ 0 := by
    intro h; rw [h] at hv_val; simp at hv_val; linarith
  have hvar : Var[fun x : ℝ => x; gaussianReal 0 v] = (v : ℝ) := variance_fun_id_gaussianReal
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simp only [integral_id_gaussianReal, sub_zero] at hvar
  rw [gaussianReal_of_var_ne_zero 0 hv0,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 v)
      (ae_of_all _ (fun x => gaussianPDF_lt_top))] at hvar
  have hre : (fun x : ℝ => (gaussianPDF 0 v x).toReal • x ^ 2) =
      fun x : ℝ => gaussianPDFReal 0 v x * x ^ 2 := by
    ext x
    rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x)]
  rw [hre, hv_val] at hvar
  have hfun : (fun t : ℝ => (t ^ 2 / (4 * τ)) *
        ((Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-(t ^ 2) / (4 * τ)))) =
      fun t : ℝ => (1 / (4 * τ)) * (gaussianPDFReal 0 v t * t ^ 2) := by
    ext t
    simp only [gaussianPDFReal, hv_val, sub_zero]
    have h1 : 2 * Real.pi * (2 * τ) = 4 * Real.pi * τ := by ring
    have h2 : -(t ^ 2) / (2 * (2 * τ)) = -(t ^ 2) / (4 * τ) := by ring
    rw [h1, h2]
    ring
  rw [hfun, integral_const_mul, hvar]
  field_simp [ne_of_gt hτ]
  ring

private lemma gaussian1d_integrable {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun t : ℝ => (Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-(t ^ 2) / (4 * τ))) := by
  set v : NNReal := Real.toNNReal (2 * τ)
  have hv_val : (v : ℝ) = 2 * τ := by simp [v, show (0 : ℝ) ≤ 2 * τ by linarith]
  have hpdf : (fun t : ℝ => (Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-(t ^ 2) / (4 * τ))) =
      gaussianPDFReal 0 v := by
    ext t
    simp only [gaussianPDFReal, hv_val, sub_zero]
    have h1 : 2 * Real.pi * (2 * τ) = 4 * Real.pi * τ := by ring
    have h2 : -(t ^ 2) / (2 * (2 * τ)) = -(t ^ 2) / (4 * τ) := by ring
    rw [h1, h2]
  rw [hpdf]
  exact integrable_gaussianPDFReal 0 v

private lemma gaussian1d_sq_integrable {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun t : ℝ => (t ^ 2 / (4 * τ)) *
      ((Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-(t ^ 2) / (4 * τ)))) := by
  have h1 : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-(1 / (4 * τ)) * t ^ 2)) := by
    simpa [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (b := 1 / (4 * τ)) (s := 2) (by positivity) (by norm_num)
  have hfun : (fun t : ℝ => (t ^ 2 / (4 * τ)) *
        ((Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-(t ^ 2) / (4 * τ)))) =
      fun t : ℝ => ((Real.sqrt (4 * Real.pi * τ))⁻¹ / (4 * τ)) *
        (t ^ 2 * Real.exp (-(1 / (4 * τ)) * t ^ 2)) := by
    ext t
    have harg : -(1 / (4 * τ)) * t ^ 2 = -(t ^ 2) / (4 * τ) := by ring
    rw [harg]
    ring
  rw [hfun]
  exact h1.const_mul _

end OMA.P_mo_131566

theorem OMA.solution : type_of% @OMA.S_mo_131566.main := by
  open MeasureTheory in
  constructor
  · intro M _ μ n τ f hτ
    dsimp only
    intro hu_int hfu_int hu_one
    set C : ℝ := (4 * Real.pi * τ) ^ (-(n : ℝ) / 2)
    set u : M → ℝ := fun x => C * Real.exp (-f x)
    have h4piτ : 0 < 4 * Real.pi * τ := by positivity
    have hC_pos : 0 < C := Real.rpow_pos_of_pos h4piτ _
    have hlog_u : ∀ x : M, u x * Real.log (u x) =
        (-(n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) * u x - f x * u x := by
      intro x
      simp only [u, C]
      rw [Real.log_mul (ne_of_gt hC_pos) (ne_of_gt (Real.exp_pos _)),
        Real.log_rpow h4piτ, Real.log_exp]
      ring
    have h_ent : ∫ x, u x * Real.log (u x) ∂μ =
        (-(n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) - ∫ x, f x * u x ∂μ := by
      simp_rw [hlog_u]
      rw [integral_sub (hu_int.const_mul _) hfu_int, integral_const_mul, hu_one, mul_one]
    have h_lhs : ∫ x, (-f x + (n : ℝ) / 2) * u x ∂μ =
        -(∫ x, f x * u x ∂μ) + ((n : ℝ) / 2) := by
      have hfun : (fun x => (-f x + (n : ℝ) / 2) * u x) =
          fun x => ((n : ℝ) / 2) * u x - f x * u x := by ext x; ring
      rw [hfun, integral_sub (hu_int.const_mul _) hfu_int,
        integral_const_mul, hu_one, mul_one]
      ring
    rw [h_lhs, h_ent]
    ring
  · intro n τ hτ
    dsimp only
    let g : ℝ → ℝ := fun t => (Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-(t ^ 2) / (4 * τ))
    have h4piτ : 0 < 4 * Real.pi * τ := by positivity
    have hu_prod : (fun x : Fin n → ℝ =>
          (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-((∑ i : Fin n, x i ^ 2) / (4 * τ)))) =
        fun x : Fin n → ℝ => ∏ i : Fin n, g (x i) := by
      ext x
      simp only [g, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      have hpow : ((Real.sqrt (4 * Real.pi * τ))⁻¹) ^ n = (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) := by
        rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h4piτ),
          ← Real.rpow_neg (le_of_lt h4piτ)]
        congr 1
        ring
      have hsum : ∑ i : Fin n, -(x i ^ 2) / (4 * τ) = -((∑ i : Fin n, x i ^ 2) / (4 * τ)) := by
        rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
      rw [hpow, hsum]
    have hu_int_val : ∫ x : Fin n → ℝ,
        (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-((∑ i : Fin n, x i ^ 2) / (4 * τ))) = 1 := by
      rw [hu_prod, integral_fintype_prod_volume_eq_prod]
      have hg1 : ∫ t : ℝ, g t = 1 := OMA.P_mo_131566.gaussian1d_integral hτ
      simp [hg1]
    have hterm_int_val : ∀ k : Fin n,
        ∫ x : Fin n → ℝ, ((x k) ^ 2 / (4 * τ)) * ∏ i : Fin n, g (x i) = 1 / 2 := by
      intro k
      let h : Fin n → ℝ → ℝ := fun i t => if i = k then (t ^ 2 / (4 * τ)) * g t else g t
      have hprod : (fun x : Fin n → ℝ => ((x k) ^ 2 / (4 * τ)) * ∏ i : Fin n, g (x i)) =
          fun x : Fin n → ℝ => ∏ i : Fin n, h i (x i) := by
        ext x
        rw [← Finset.mul_prod_erase Finset.univ (fun i => g (x i)) (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ (fun i => h i (x i)) (Finset.mem_univ k)]
        simp only [h, ↓reduceIte, mul_assoc]
        congr 2
        apply Finset.prod_congr rfl
        intro i hi
        simp [Finset.ne_of_mem_erase hi]
      rw [hprod, integral_fintype_prod_volume_eq_prod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [h, ↓reduceIte]
      have hrest : ∏ i ∈ Finset.univ.erase k, ∫ t : ℝ, (if i = k then (t ^ 2 / (4 * τ)) * g t else g t) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
        exact OMA.P_mo_131566.gaussian1d_integral hτ
      rw [hrest, mul_one]
      exact OMA.P_mo_131566.gaussian1d_sq_integral hτ
    have hterm_integrable : ∀ k : Fin n,
        Integrable (fun x : Fin n → ℝ => ((x k) ^ 2 / (4 * τ)) * ∏ i : Fin n, g (x i)) := by
      intro k
      let h : Fin n → ℝ → ℝ := fun i t => if i = k then (t ^ 2 / (4 * τ)) * g t else g t
      have hprod : (fun x : Fin n → ℝ => ((x k) ^ 2 / (4 * τ)) * ∏ i : Fin n, g (x i)) =
          fun x : Fin n → ℝ => ∏ i : Fin n, h i (x i) := by
        ext x
        rw [← Finset.mul_prod_erase Finset.univ (fun i => g (x i)) (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ (fun i => h i (x i)) (Finset.mem_univ k)]
        simp only [h, ↓reduceIte, mul_assoc]
        congr 2
        apply Finset.prod_congr rfl
        intro i hi
        simp [Finset.ne_of_mem_erase hi]
      rw [hprod]
      have hint : ∀ i : Fin n, Integrable (h i) := by
        intro i
        by_cases hik : i = k
        · subst hik; simp only [h, ↓reduceIte]; exact OMA.P_mo_131566.gaussian1d_sq_integrable hτ
        · simp only [h, hik, ↓reduceIte]; exact OMA.P_mo_131566.gaussian1d_integrable hτ
      exact Integrable.fintype_prod hint
    have hfu_eq : (fun x : Fin n → ℝ =>
          ((∑ i : Fin n, x i ^ 2) / (4 * τ)) *
            ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-((∑ i : Fin n, x i ^ 2) / (4 * τ))))) =
        fun x : Fin n → ℝ => ∑ k : Fin n, ((x k) ^ 2 / (4 * τ)) * ∏ i : Fin n, g (x i) := by
      ext x
      rw [congr_fun hu_prod x, Finset.sum_div, Finset.sum_mul]
    have hfu_val : ∫ x : Fin n → ℝ,
        ((∑ i : Fin n, x i ^ 2) / (4 * τ)) *
          ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-((∑ i : Fin n, x i ^ 2) / (4 * τ)))) =
        (n : ℝ) / 2 := by
      rw [hfu_eq, integral_finset_sum Finset.univ (fun k _ => hterm_integrable k)]
      simp_rw [hterm_int_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hu_integrable : Integrable (fun x : Fin n → ℝ =>
        (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-((∑ i : Fin n, x i ^ 2) / (4 * τ)))) := by
      rw [hu_prod]
      exact Integrable.fintype_prod (fun _ => OMA.P_mo_131566.gaussian1d_integrable hτ)
    have hfu_integrable : Integrable (fun x : Fin n → ℝ =>
        ((∑ i : Fin n, x i ^ 2) / (4 * τ)) *
          ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-((∑ i : Fin n, x i ^ 2) / (4 * τ))))) := by
      rw [hfu_eq]
      exact integrable_finset_sum Finset.univ (fun k _ => hterm_integrable k)
    refine ⟨hu_int_val, hfu_val, ?_⟩
    have hsplit : (fun x : Fin n → ℝ =>
          (-((∑ i : Fin n, x i ^ 2) / (4 * τ)) + (n : ℝ) / 2) *
            ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-((∑ i : Fin n, x i ^ 2) / (4 * τ))))) =
        fun x : Fin n → ℝ =>
          ((n : ℝ) / 2) *
            ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-((∑ i : Fin n, x i ^ 2) / (4 * τ)))) -
          ((∑ i : Fin n, x i ^ 2) / (4 * τ)) *
            ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-((∑ i : Fin n, x i ^ 2) / (4 * τ)))) := by
      ext x; ring
    rw [hsplit, integral_sub (hu_integrable.const_mul _) hfu_integrable,
      integral_const_mul, hfu_val, hu_int_val]
    ring
