import OMAStatements.S_mo_453792
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

open MeasureTheory Set Real

private lemma image_sq_Ioi : (fun t : ℝ => t ^ 2) '' Ioi 0 = Ioi 0 := by
  ext y
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨t, ht, rfl⟩
    positivity
  · intro hy
    exact ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt hy.le⟩

private lemma image_inv_Ioi_zero : (fun t : ℝ => t⁻¹) '' Ioi 0 = Ioi 0 := by
  ext y
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact inv_pos.mpr ht
  · intro hy
    exact ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩

private lemma image_sub_inv_Ioi : (fun t : ℝ => t - t⁻¹) '' Ioi 0 = univ := by
  ext u
  simp only [mem_image, mem_Ioi, mem_univ, iff_true]
  let r := Real.sqrt (u ^ 2 + 4)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = u ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hgt : |u| < r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
  have hu_lt : -u < r := (neg_le_abs u).trans_lt hgt
  refine ⟨(u + r) / 2, by linarith, ?_⟩
  have hne : u + r ≠ 0 := by linarith
  have hne2 : r - u ≠ 0 := by linarith [(le_abs_self u).trans_lt hgt]
  have hinv : ((u + r) / 2)⁻¹ = (r - u) / 2 := by
    rw [inv_eq_iff_eq_inv]
    field_simp [hne, hne2]
    nlinarith [hr_sq]
  rw [hinv]
  ring

private lemma injOn_sub_inv_Ioi : InjOn (fun t : ℝ => t - t⁻¹) (Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have h1 : (a - b) * (a * b + 1) = 0 := by
    have : a - a⁻¹ = b - b⁻¹ := hab
    have hmul : a * b * (a - a⁻¹) = a * b * (b - b⁻¹) := congrArg (fun x => a * b * x) this
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    field_simp at hmul
    linarith
  have hpos : 0 < a * b + 1 := by positivity
  rcases mul_eq_zero.mp h1 with h | h
  · linarith
  · linarith

theorem OMA.solution : type_of% @OMA.S_mo_453792.main := by
  intro z hz
  have hs : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  -- Step 1: Change of variables y = t^2
  have hsq_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * t) (Ioi 0) t := by
    intro t _
    simpa [pow_one] using (hasDerivAt_pow 2 t).hasDerivWithinAt
  have hsq_inj : InjOn (fun t : ℝ => t ^ 2) (Ioi 0) := by
    intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    nlinarith
  have hstep1 :
      ∫ y in Ioi (0 : ℝ), exp (-(y + y⁻¹) * z / 2) * y ^ (-(1 / 2 : ℝ)) =
      2 * exp (-z) * ∫ t in Ioi (0 : ℝ), exp (-(z / 2) * (t - t⁻¹) ^ 2) := by
    conv_lhs => rw [← image_sq_Ioi,
      integral_image_eq_integral_abs_deriv_smul hs hsq_deriv hsq_inj]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hs fun t ht => ?_
    simp only [mem_Ioi] at ht
    rw [smul_eq_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * t)]
    have hpow : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
      norm_num
      exact Real.rpow_neg_one t
    rw [hpow]
    have hne : t ≠ 0 := ht.ne'
    have hexp : -(t ^ 2 + (t ^ 2)⁻¹) * z / 2 = -z + -(z / 2) * (t - t⁻¹) ^ 2 := by
      field_simp
      ring
    rw [hexp, Real.exp_add]
    field_simp
  -- Step 2: Change of variables u = t - t⁻¹ gives 2 * I = √(π / (z / 2))
  have hsub_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x - x⁻¹) (1 + (t ^ 2)⁻¹) (Ioi 0) t := by
    intro t ht
    simp only [mem_Ioi] at ht
    have h1 := (hasDerivAt_id t).fun_sub (hasDerivAt_inv ht.ne')
    simpa [sub_neg_eq_add] using h1.hasDerivWithinAt
  have hgauss : ∫ u : ℝ, exp (-(z / 2) * u ^ 2) = √(π / (z / 2)) := integral_gaussian (z / 2)
  have hgauss_int : IntegrableOn (fun u : ℝ => exp (-(z / 2) * u ^ 2)) univ volume := by
    rw [integrableOn_univ]
    exact integrable_exp_neg_mul_sq (by linarith)
  have hsum_int : IntegrableOn
      (fun t : ℝ => (1 + (t ^ 2)⁻¹) * exp (-(z / 2) * (t - t⁻¹) ^ 2)) (Ioi 0) volume := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul hs hsub_deriv injOn_sub_inv_Ioi
      (fun u => exp (-(z / 2) * u ^ 2))).mp (by rwa [image_sub_inv_Ioi])
    refine h.congr_fun (fun t ht => ?_) hs
    simp only [mem_Ioi] at ht
    dsimp only
    rw [smul_eq_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + (t ^ 2)⁻¹)]
  have hsum_eq :
      ∫ t in Ioi (0 : ℝ), (1 + (t ^ 2)⁻¹) * exp (-(z / 2) * (t - t⁻¹) ^ 2) =
      √(π / (z / 2)) := by
    rw [← hgauss]
    conv_rhs => rw [← setIntegral_univ, ← image_sub_inv_Ioi,
      integral_image_eq_integral_abs_deriv_smul hs hsub_deriv injOn_sub_inv_Ioi]
    refine setIntegral_congr_fun hs fun t ht => ?_
    simp only [mem_Ioi] at ht
    rw [smul_eq_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + (t ^ 2)⁻¹)]
  have hcont_g : ContinuousOn (fun t : ℝ => exp (-(z / 2) * (t - t⁻¹) ^ 2)) (Ioi 0) := by
    refine ContinuousOn.rexp (continuousOn_const.mul ((continuousOn_id.sub ?_).pow 2))
    exact continuousOn_inv₀.mono fun t ht => ne_of_gt ht
  have hg_int : IntegrableOn (fun t : ℝ => exp (-(z / 2) * (t - t⁻¹) ^ 2)) (Ioi 0) volume := by
    refine hsum_int.mono' (hcont_g.aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have h1 : (1 : ℝ) ≤ 1 + (t ^ 2)⁻¹ := by linarith [inv_nonneg.mpr (sq_nonneg t)]
    nlinarith [Real.exp_pos (-(z / 2) * (t - t⁻¹) ^ 2)]
  have hinv_g_int : IntegrableOn
      (fun t : ℝ => (t ^ 2)⁻¹ * exp (-(z / 2) * (t - t⁻¹) ^ 2)) (Ioi 0) volume := by
    have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹ * exp (-(z / 2) * (t - t⁻¹) ^ 2)) (Ioi 0) :=
      (continuousOn_inv₀.comp (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (ne_of_gt ht)).mul hcont_g
    refine hsum_int.mono' (hcont.aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [Real.exp_pos (-(z / 2) * (t - t⁻¹) ^ 2)]
  -- Step 3: Change of variables t ↦ t⁻¹ shows both pieces have the same integral
  have hinv_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) (Ioi 0) t := by
    intro t ht
    exact (hasDerivAt_inv (ne_of_gt ht)).hasDerivWithinAt
  have hinv_inj : InjOn (fun t : ℝ => t⁻¹) (Ioi 0) := fun a _ b _ h => inv_injective h
  have hinv_eq :
      ∫ t in Ioi (0 : ℝ), exp (-(z / 2) * (t - t⁻¹) ^ 2) =
      ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ * exp (-(z / 2) * (t - t⁻¹) ^ 2) := by
    conv_lhs => rw [← image_inv_Ioi_zero]
    rw [integral_image_eq_integral_abs_deriv_smul hs hinv_deriv hinv_inj]
    refine setIntegral_congr_fun hs fun t ht => ?_
    simp only [mem_Ioi] at ht
    rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (t ^ 2)⁻¹), inv_inv]
    have hsq : (t⁻¹ - t) ^ 2 = (t - t⁻¹) ^ 2 := by ring
    rw [hsq]
  have hI : ∫ t in Ioi (0 : ℝ), exp (-(z / 2) * (t - t⁻¹) ^ 2) = √(π / (2 * z)) := by
    have hadd :
        (∫ t in Ioi (0 : ℝ), exp (-(z / 2) * (t - t⁻¹) ^ 2)) +
        (∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ * exp (-(z / 2) * (t - t⁻¹) ^ 2)) =
        √(π / (z / 2)) := by
      rw [← integral_add hg_int hinv_g_int, ← hsum_eq]
      refine setIntegral_congr_fun hs fun t _ => ?_
      ring
    rw [← hinv_eq] at hadd
    have hsqrt : √(π / (z / 2)) = 2 * √(π / (2 * z)) := by
      have h1 : π / (z / 2) = 4 * (π / (2 * z)) := by field_simp; ring
      have h4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
    linarith
  rw [hstep1, hI]
  ring
