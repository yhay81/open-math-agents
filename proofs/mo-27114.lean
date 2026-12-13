import OMAStatements.S_mo_27114
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory

private lemma hasDerivAt_cexp_freq (ω x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)))
      (-Complex.I * (ω : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ => (-Complex.I * (ω : ℂ)) * (t : ℂ))
      (-Complex.I * (ω : ℂ)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (ω : ℂ))
  have h2 := h1.cexp
  convert h2 using 1
  ring

private lemma ibp_compact {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf_diff : Differentiable ℝ f) (hf'_cont : Continuous (deriv f))
    (hf_zero : ∀ x, R ≤ |x| → f x = 0) (ω : ℝ) :
    ∫ x in (-R)..R, deriv f x * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) =
      (Complex.I * (ω : ℂ)) *
        ∫ x in (-R)..R, f x * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) := by
  set e : ℝ → ℂ := fun t => Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
  have he_deriv : ∀ x, HasDerivAt e (-Complex.I * (ω : ℂ) * e x) x :=
    fun x => hasDerivAt_cexp_freq ω x
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun x => (he_deriv x).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := e) (v := f) (u' := fun x => -Complex.I * (ω : ℂ) * e x) (v' := deriv f)
    (a := -R) (b := R)
    he_cont.continuousOn hf_diff.continuous.continuousOn
    (fun x _ => he_deriv x)
    (fun x _ => (hf_diff x).hasDerivAt)
    ((continuous_const.mul he_cont).intervalIntegrable _ _)
    (hf'_cont.intervalIntegrable _ _)
  have hfR : f R = 0 := hf_zero R (by rw [abs_of_pos hR])
  have hfnegR : f (-R) = 0 := hf_zero (-R) (by rw [abs_neg, abs_of_pos hR])
  have hcomm1 : (∫ x in (-R)..R, deriv f x * e x) = ∫ x in (-R)..R, e x * deriv f x := by
    refine intervalIntegral.integral_congr fun x _ => mul_comm _ _
  have hcomm2 : (∫ x in (-R)..R, (-Complex.I * (ω : ℂ) * e x) * f x) =
      (-Complex.I * (ω : ℂ)) * ∫ x in (-R)..R, f x * e x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => by ring
  rw [hcomm1, hibp, hfR, hfnegR, mul_zero, mul_zero, sub_self, zero_sub, hcomm2]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_27114.main := by
  intro y hy hsupp ω
  have hbd : Bornology.IsBounded (tsupport y) := hsupp.isBounded
  obtain ⟨R₀, hR₀⟩ := hbd.subset_closedBall (0 : ℝ)
  set R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  have hnot_tsupp : ∀ x : ℝ, R ≤ |x| → x ∉ tsupport y := by
    intro x hx hmem
    have hle : |x| ≤ R₀ := by
      have := hR₀ hmem
      simpa [Metric.mem_closedBall, Real.dist_eq] using this
    have : R₀ < R := by linarith [le_max_left R₀ 0]
    linarith
  have hy_zero : ∀ x : ℝ, R ≤ |x| → y x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport (hnot_tsupp x hx)
  have hdy_zero : ∀ x : ℝ, R ≤ |x| → deriv y x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hmem =>
      hnot_tsupp x hx (tsupport_deriv_subset hmem)
  have hddy_zero : ∀ x : ℝ, R ≤ |x| → deriv (deriv y) x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hmem =>
      hnot_tsupp x hx (tsupport_deriv_subset (tsupport_deriv_subset hmem))
  have hy_diff : Differentiable ℝ y := hy.differentiable (by norm_num)
  have hdy_contDiff : ContDiff ℝ 1 (deriv y) := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) y := by
      have heq : (((1 : ℕ) + 1 : ℕ) : WithTop ℕ∞) = 2 := by norm_num
      rwa [show ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 by norm_num]
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have hdy_diff : Differentiable ℝ (deriv y) := hdy_contDiff.differentiable (by norm_num)
  have hddy_cont : Continuous (deriv (deriv y)) :=
    hdy_contDiff.continuous_deriv (by norm_num)
  have hfull : ∀ g : ℝ → ℂ, (∀ x : ℝ, R ≤ |x| → g x = 0) →
      (∫ x : ℝ, g x) = ∫ x in (-R)..R, g x := by
    intro g hg
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hg x ?_
    simp only [Set.mem_Ioc, not_and, not_le] at hx
    by_cases h1 : -R < x
    · have h2 : R < x := hx h1
      rw [abs_of_pos (by linarith)]
      linarith
    · push Not at h1
      rw [abs_of_nonpos (by linarith)]
      linarith
  rw [hfull _ (fun x hx => by simp [hddy_zero x hx]),
      hfull _ (fun x hx => by simp [hy_zero x hx])]
  rw [ibp_compact hR hdy_diff hddy_cont hdy_zero ω,
      ibp_compact hR hy_diff hdy_diff.continuous hy_zero ω]
  ring_nf
  rw [Complex.I_sq]
  ring
