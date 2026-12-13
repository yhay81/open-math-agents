import OMAStatements.S_mo_191383
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open OMA.S_mo_191383 MeasureTheory Filter

private lemma dirichletMode_integrals (R : ℝ) (hR : 0 < R) :
    dirichletMode R 0 = 0 ∧
    dirichletMode R R = 0 ∧
    (∫ t in (0 : ℝ)..R, (dirichletMode R t) ^ 2) = R / 2 ∧
    (∫ t in (0 : ℝ)..R, (deriv (dirichletMode R) t) ^ 2) = Real.pi ^ 2 / (2 * R) := by
  have hRne : R ≠ 0 := ne_of_gt hR
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc_ne : Real.pi / R ≠ 0 := div_ne_zero hpi_ne hRne
  have h0 : dirichletMode R 0 = 0 := by simp [dirichletMode]
  have hR0 : dirichletMode R R = 0 := by
    unfold dirichletMode
    rw [mul_div_cancel_right₀ _ hRne, Real.sin_pi]
  have hderiv : ∀ t : ℝ, deriv (dirichletMode R) t = (Real.pi / R) * Real.cos (Real.pi * t / R) := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => Real.pi * x / R) (Real.pi / R) t := by
      have hlin : HasDerivAt (fun x : ℝ => (Real.pi / R) * x) ((Real.pi / R) * 1) t :=
        (hasDerivAt_id t).const_mul (Real.pi / R)
      convert hlin using 1
      · ext x; ring
      · ring
    have h2 : HasDerivAt (dirichletMode R) (Real.cos (Real.pi * t / R) * (Real.pi / R)) t :=
      h1.sin
    rw [h2.deriv, mul_comm]
  have hsin_int : (∫ t in (0 : ℝ)..R, (dirichletMode R t) ^ 2) = R / 2 := by
    have hrew : ∀ t : ℝ, (dirichletMode R t) ^ 2 = Real.sin ((Real.pi / R) * t) ^ 2 := by
      intro t; unfold dirichletMode; congr 2; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hc_ne]
    rw [mul_zero, div_mul_cancel₀ _ hRne, integral_sin_sq]
    simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, zero_add, smul_eq_mul]
    field_simp [hpi_ne, hRne]
  have hcos_int : (∫ t in (0 : ℝ)..R, (deriv (dirichletMode R) t) ^ 2) = Real.pi ^ 2 / (2 * R) := by
    have hrew : ∀ t : ℝ, (deriv (dirichletMode R) t) ^ 2 =
        (Real.pi / R) ^ 2 * Real.cos ((Real.pi / R) * t) ^ 2 := by
      intro t
      rw [hderiv t, mul_pow]
      congr 3
      ring
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hc_ne]
    rw [mul_zero, div_mul_cancel₀ _ hRne, integral_cos_sq]
    simp only [Real.sin_zero, Real.sin_pi, mul_zero, sub_zero, zero_add, smul_eq_mul]
    field_simp [hpi_ne, hRne]
  exact ⟨h0, hR0, hsin_int, hcos_int⟩

theorem OMA.solution : type_of% @OMA.S_mo_191383.main := by
  refine ⟨?_, ?_, dirichletMode_integrals, ?_⟩
  · intro μ u u' hμ hu hu' hlim hInt
    have hu_cont : ContinuousOn u (Set.Ici (0 : ℝ)) :=
      fun t ht => (hu t ht).continuousAt.continuousWithinAt
    have hR_bound : ∀ R : ℝ, 0 < R →
        μ * u 0 ^ 2 - μ * u R ^ 2 ≤ ∫ t in Set.Ioi (0 : ℝ), (u' t ^ 2 + μ ^ 2 * u t ^ 2) := by
      intro R hR
      have hsub : Set.uIcc (0 : ℝ) R ⊆ Set.Ici (0 : ℝ) := by
        rw [Set.uIcc_of_le (le_of_lt hR)]
        exact Set.Icc_subset_Ici_self
      have hderiv_sq : ∀ t ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun x => -μ * u x ^ 2) (-2 * μ * u t * u' t) t := by
        intro t ht
        have h1 : HasDerivAt (fun x => -μ * u x ^ 2) (-μ * ((2 : ℕ) * u t ^ (2 - 1) * u' t)) t :=
          ((hu t (hsub ht)).pow 2).const_mul (-μ)
        refine h1.congr_deriv ?_
        push_cast
        ring
      have hcont_prod : ContinuousOn (fun t => -2 * μ * u t * u' t) (Set.uIcc (0 : ℝ) R) :=
        ((continuousOn_const.mul (hu_cont.mono hsub)).mul (hu'.mono hsub))
      have hFTC : (∫ t in (0 : ℝ)..R, (-2 * μ * u t * u' t)) = (-μ * u R ^ 2) - (-μ * u 0 ^ 2) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq
          (hcont_prod.intervalIntegrable (μ := volume))
      have hcont_energy : ContinuousOn (fun t => u' t ^ 2 + μ ^ 2 * u t ^ 2) (Set.uIcc (0 : ℝ) R) :=
        ((hu'.mono hsub).pow 2).add (continuousOn_const.mul ((hu_cont.mono hsub).pow 2))
      have hle_int : (∫ t in (0 : ℝ)..R, (-2 * μ * u t * u' t)) ≤
          ∫ t in (0 : ℝ)..R, (u' t ^ 2 + μ ^ 2 * u t ^ 2) := by
        refine intervalIntegral.integral_mono_on (le_of_lt hR)
          (hcont_prod.intervalIntegrable (μ := volume))
          (hcont_energy.intervalIntegrable (μ := volume)) ?_
        intro t _
        have hsq : 0 ≤ (u' t + μ * u t) ^ 2 := sq_nonneg _
        nlinarith
      have hIoc_le : (∫ t in (0 : ℝ)..R, (u' t ^ 2 + μ ^ 2 * u t ^ 2)) ≤
          ∫ t in Set.Ioi (0 : ℝ), (u' t ^ 2 + μ ^ 2 * u t ^ 2) := by
        rw [intervalIntegral.integral_of_le (le_of_lt hR)]
        refine setIntegral_mono_set hInt ?_ (Eventually.of_forall Set.Ioc_subset_Ioi_self)
        exact Eventually.of_forall (fun t => by positivity)
      linarith
    have hlim_lhs : Tendsto (fun R : ℝ => μ * u 0 ^ 2 - μ * u R ^ 2) atTop (nhds (μ * u 0 ^ 2)) := by
      have hsq : Tendsto (fun R : ℝ => μ * u R ^ 2) atTop (nhds 0) := by
        simpa using (hlim.pow 2).const_mul μ
      simpa using tendsto_const_nhds.sub hsq
    exact le_of_tendsto hlim_lhs
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact hR_bound R hR)
  · intro μ g hμ
    refine ⟨by simp [poissonMode], ?_⟩
    have hderiv : ∀ t : ℝ, deriv (poissonMode μ g) t = -μ * g * Real.exp (-μ * t) := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => -μ * x) (-μ) t := by
        simpa using (hasDerivAt_id t).const_mul (-μ)
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-μ * x)) (Real.exp (-μ * t) * (-μ)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-μ * t)).comp t h1
      have h3 : HasDerivAt (poissonMode μ g) (g * (Real.exp (-μ * t) * (-μ))) t :=
        h2.const_mul g
      rw [h3.deriv]
      ring
    have hrew : ∀ t : ℝ,
        deriv (poissonMode μ g) t ^ 2 + μ ^ 2 * poissonMode μ g t ^ 2 =
          (2 * μ ^ 2 * g ^ 2) * Real.exp (-(2 * μ) * t) := by
      intro t
      rw [hderiv t]
      unfold poissonMode
      have hexp : Real.exp (-μ * t) ^ 2 = Real.exp (-(2 * μ) * t) := by
        rw [sq, ← Real.exp_add]
        congr 1; ring
      calc
        (-μ * g * Real.exp (-μ * t)) ^ 2 + μ ^ 2 * (g * Real.exp (-μ * t)) ^ 2
          = (2 * μ ^ 2 * g ^ 2) * Real.exp (-μ * t) ^ 2 := by ring
        _ = (2 * μ ^ 2 * g ^ 2) * Real.exp (-(2 * μ) * t) := by rw [hexp]
    simp_rw [hrew, integral_const_mul]
    have h2μ : 0 < 2 * μ := by linarith
    have hexp_int : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * μ) * t)) = 1 / (2 * μ) := by
      let F : ℝ → ℝ := fun t => -(1 / (2 * μ)) * Real.exp (-(2 * μ) * t)
      have hF_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.exp (-(2 * μ) * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => -(2 * μ) * x) (-(2 * μ)) t := by
          simpa using (hasDerivAt_id t).const_mul (-(2 * μ))
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(2 * μ) * x))
            (Real.exp (-(2 * μ) * t) * (-(2 * μ))) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(2 * μ) * t)).comp t h1
        have h3 : HasDerivAt F (-(1 / (2 * μ)) * (Real.exp (-(2 * μ) * t) * (-(2 * μ)))) t :=
          h2.const_mul (-(1 / (2 * μ)))
        refine h3.congr_deriv ?_
        have hne : 2 * μ ≠ 0 := ne_of_gt h2μ
        field_simp [hne]
      have hF_lim : Tendsto F atTop (nhds 0) := by
        have hlin : Tendsto (fun t : ℝ => (2 * μ) * t) atTop atTop :=
          Tendsto.const_mul_atTop h2μ tendsto_id
        have hexp : Tendsto (fun t : ℝ => Real.exp (-(2 * μ) * t)) atTop (nhds 0) := by
          have := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
          refine this.congr (fun t => ?_)
          dsimp [Function.comp_def]
          congr 1; ring
        simpa [F] using hexp.const_mul (-(1 / (2 * μ)))
      have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-(2 * μ) * t) :=
        fun t _ => le_of_lt (Real.exp_pos _)
      have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv hnonneg hF_lim
      simp only [F, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hval
      exact hval
    rw [hexp_int]
    have hμne : μ ≠ 0 := ne_of_gt hμ
    field_simp [hμne]
  · intro C hC
    let R : ℝ := Real.pi / Real.sqrt C + 1
    have hR : 0 < R := by
      have : 0 < Real.pi / Real.sqrt C := div_pos Real.pi_pos (Real.sqrt_pos.mpr hC)
      linarith
    refine ⟨R, hR, ?_⟩
    obtain ⟨_, _, hsin, hcos⟩ := dirichletMode_integrals R hR
    rw [hsin, hcos]
    have hsqrt_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
    have hR_gt : Real.pi / Real.sqrt C < R := by dsimp [R]; linarith
    have hmul : Real.pi < R * Real.sqrt C := (div_lt_iff₀ hsqrt_pos).mp hR_gt
    have hsq : Real.pi ^ 2 < (R * Real.sqrt C) ^ 2 := by
      nlinarith [Real.pi_pos]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hC)] at hsq
    have h2R : 0 < 2 * R := by linarith
    rw [div_lt_iff₀ h2R]
    nlinarith
