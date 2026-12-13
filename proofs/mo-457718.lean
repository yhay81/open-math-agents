import OMAStatements.S_mo_457718
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory

namespace OMA.P_mo_457718

private lemma hasDerivAt_cexp_freq (ω t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ => (Complex.I * (ω : ℂ)) * (s : ℂ)) (Complex.I * (ω : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    simpa using h1.const_mul (Complex.I * (ω : ℂ))
  have hexp := hlin.cexp
  convert hexp using 1
  ring

private lemma ibp_step {a b ω : ℝ} (hab : a ≤ b) (hω : 0 < ω) {ψ : ℝ → ℂ}
    (hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ ψ t)
    (hcont : ContinuousOn ψ (Set.Icc a b))
    (hcont' : ContinuousOn (deriv ψ) (Set.Icc a b))
    (ha : ψ a = 0) (hb : ψ b = 0) :
    ∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ t =
      -(1 / (Complex.I * (ω : ℂ))) *
        ∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * deriv ψ t := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hne : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hω))
  have hexp_cont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * ψ s)
        (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ t +
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * deriv ψ t) t := by
    intro t ht
    rw [huIcc] at ht
    exact (hasDerivAt_cexp_freq ω t).mul (hdiff t ht).hasDerivAt
  have hi1 : IntervalIntegrable
      (fun t : ℝ => Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ t)
      volume a b := by
    have hc : ContinuousOn
        (fun t : ℝ => (Complex.I * (ω : ℂ)) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ t))
        (Set.uIcc a b) := by
      rw [huIcc]
      exact continuousOn_const.mul (hexp_cont.continuousOn.mul hcont)
    simpa [mul_assoc] using hc.intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * deriv ψ t) volume a b := by
    have hc : ContinuousOn
        (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * deriv ψ t) (Set.uIcc a b) := by
      rw [huIcc]
      exact hexp_cont.continuousOn.mul hcont'
    exact hc.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.add hi2)
  rw [hb, ha, mul_zero, mul_zero, sub_self] at hftc
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  have hpull : ∫ t in a..b,
        Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ t =
      Complex.I * (ω : ℂ) *
        ∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ t := by
    have hfun : (fun t : ℝ =>
        Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ t) =
        fun t : ℝ => (Complex.I * (ω : ℂ)) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ t) := by
      funext t; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hpull] at hftc
  have hmul := congrArg (fun z : ℂ => -(1 / (Complex.I * (ω : ℂ))) * z) hftc
  simp only [mul_zero] at hmul
  have hcancel : -(1 / (Complex.I * (ω : ℂ))) *
      (Complex.I * (ω : ℂ) * ∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ t) =
      -(∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ t) := by
    have hωne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hω)
    field_simp [hne, hωne]
  rw [mul_add, hcancel] at hmul
  exact eq_of_sub_eq_zero (by linear_combination -hmul)

private lemma ibp_iter {a b ω : ℝ} (hab : a ≤ b) (hω : 0 < ω) :
    ∀ (m : ℕ) (φ : ℝ → ℂ),
      (∀ r : ℕ, r < m → ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (deriv^[r] φ) t) →
      (∀ r : ℕ, r ≤ m → ContinuousOn (deriv^[r] φ) (Set.Icc a b)) →
      (∀ r : ℕ, r < m → deriv^[r] φ a = 0 ∧ deriv^[r] φ b = 0) →
      ∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * φ t =
        (-(1 / (Complex.I * (ω : ℂ)))) ^ m *
          ∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * deriv^[m] φ t
  | 0, φ, _, _, _ => by simp
  | m + 1, φ, hdiff, hcont, hvan => by
    have hstep := ibp_step hab hω (hdiff 0 (by omega)) (hcont 0 (by omega))
      (by simpa using hcont 1 (by omega)) (hvan 0 (by omega)).1 (hvan 0 (by omega)).2
    simp only [Function.iterate_zero, id_eq] at hstep
    have hih := ibp_iter hab hω m (deriv φ)
      (fun r hr => by
        simpa [Function.iterate_succ_apply] using hdiff (r + 1) (by omega))
      (fun r hr => by
        simpa [Function.iterate_succ_apply] using hcont (r + 1) (by omega))
      (fun r hr => by
        simpa [Function.iterate_succ_apply] using hvan (r + 1) (by omega))
    rw [hstep, hih]
    have hiter : deriv^[m] (deriv φ) = deriv^[m + 1] φ := by
      funext t
      exact (Function.iterate_succ_apply deriv m φ ▸ rfl)
    rw [hiter]
    ring

private lemma norm_cexp_freq (ω t : ℝ) :
    ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
  have heq : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I (ω * t)

end OMA.P_mo_457718

theorem OMA.solution : type_of% @OMA.S_mo_457718.main := by
  constructor
  · intro a b ha hab φ hcont hnn hpos
    have hab_le : a ≤ b := le_of_lt hab
    have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab_le
    have hlow : ∀ lam : ℝ, 0 ≤ lam →
        Real.exp (a * Real.sqrt lam) * ∫ t in a..b, φ t ≤
          ∫ t in a..b, Real.exp (t * Real.sqrt lam) * φ t := by
      intro lam _
      rw [← intervalIntegral.integral_const_mul]
      have hi1 : IntervalIntegrable (fun t => Real.exp (a * Real.sqrt lam) * φ t) volume a b :=
        (huIcc ▸ (continuousOn_const.mul hcont)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t => Real.exp (t * Real.sqrt lam) * φ t) volume a b := by
        have hc : ContinuousOn (fun t => Real.exp (t * Real.sqrt lam) * φ t) (Set.Icc a b) :=
          ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn).mul hcont
        exact (huIcc ▸ hc).intervalIntegrable
      refine intervalIntegral.integral_mono_on hab_le hi1 hi2 fun t ht => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hnn t ht)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.1 (Real.sqrt_nonneg lam))
    refine ⟨hlow, ?_⟩
    intro M
    set I := ∫ t in a..b, φ t
    set L : ℝ := max (Real.log (max (M / I) 1 + 1) / a) 0
    refine ⟨L ^ 2, sq_nonneg L, ?_⟩
    have h1 := hlow (L ^ 2) (sq_nonneg L)
    have hL_nn : 0 ≤ L := le_max_right _ _
    have hsqrt : Real.sqrt (L ^ 2) = L := Real.sqrt_sq hL_nn
    rw [hsqrt] at h1 ⊢
    have hlog_le : Real.log (max (M / I) 1 + 1) ≤ a * L := by
      have hL_ge : Real.log (max (M / I) 1 + 1) / a ≤ L := le_max_left _ _
      have := mul_le_mul_of_nonneg_left hL_ge (le_of_lt ha)
      rwa [mul_div_cancel₀ _ (ne_of_gt ha)] at this
    have hexp_gt : M / I < Real.exp (a * L) := by
      have harg_pos : 0 < max (M / I) 1 + 1 := by
        have : (1 : ℝ) ≤ max (M / I) 1 := le_max_right _ _
        linarith
      have h2 : max (M / I) 1 + 1 ≤ Real.exp (a * L) := by
        rw [← Real.exp_log harg_pos]
        exact Real.exp_le_exp.mpr hlog_le
      have h3 : M / I ≤ max (M / I) 1 := le_max_left _ _
      linarith
    have hmul : M < Real.exp (a * L) * I := by
      have := mul_lt_mul_of_pos_right hexp_gt hpos
      rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
    linarith
  · intro a b hab m φ hdiff hcont hvan
    have hab_le : a ≤ b := le_of_lt hab
    have hbound : ∀ ω : ℝ, 0 < ω →
        ‖∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * φ t‖ ≤
          ω⁻¹ ^ m * ∫ t in a..b, ‖deriv^[m] φ t‖ := by
      intro ω hω
      rw [OMA.P_mo_457718.ibp_iter hab_le hω m φ hdiff hcont hvan, norm_mul, norm_pow, norm_neg,
        one_div, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hω]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr (le_of_lt hω)) m)
      have h1 := intervalIntegral.norm_integral_le_integral_norm
        (f := fun t => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * deriv^[m] φ t)
        (μ := volume) hab_le
      refine le_trans h1 (le_of_eq ?_)
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [norm_mul, OMA.P_mo_457718.norm_cexp_freq, one_mul]
    refine ⟨hbound, ?_⟩
    intro d c ω hm hc hω
    set C : ℝ := ∫ t in a..b, ‖deriv^[m] φ t‖
    have hC_nn : 0 ≤ C :=
      intervalIntegral.integral_nonneg hab_le fun t _ => norm_nonneg _
    have hp : Summable (fun k : ℕ => (C / c ^ 2) * (1 / (k : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (C / c ^ 2)
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_
      ((summable_nat_add_iff 1).mpr hp)
    intro k
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    obtain ⟨hω_pos, hω_ge⟩ := hω (k + 1) hk1
    have h1 := hbound (ω (k + 1)) hω_pos
    have hpow_ge : c ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (ω (k + 1)) ^ m := by
      rw [hm, mul_comm 2 d, pow_mul]
      have hnn : 0 ≤ c * ((k + 1 : ℕ) : ℝ) := mul_nonneg (le_of_lt hc) (Nat.cast_nonneg _)
      have hsq := pow_le_pow_left₀ hnn hω_ge 2
      have heq : (c * ((k + 1 : ℕ) : ℝ)) ^ 2 = c ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
      linarith
    have hck_pos : 0 < c ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      positivity
    have hinv_le : (ω (k + 1))⁻¹ ^ m ≤ 1 / (c ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      rw [inv_pow, one_div]
      exact inv_anti₀ hck_pos hpow_ge
    have h2 : (ω (k + 1))⁻¹ ^ m * C ≤ (C / c ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right hinv_le hC_nn
      have heq : 1 / (c ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) * C =
          (C / c ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
      linarith
    exact le_trans h1 h2
