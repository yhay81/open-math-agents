import OMAStatements.S_mo_141467
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Filter Set Topology

private lemma hasDerivAt_sqrt_mul {y : ℝ → ℝ} (hy : Differentiable ℝ y) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.sqrt t * y t)
      ((x * deriv y x + (1 / 2 : ℝ) * y x) / Real.sqrt x) x := by
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt (ne_of_gt hx)
  have h2 : HasDerivAt y (deriv y x) x := (hy x).hasDerivAt
  have hprod := h1.mul h2
  have hsq : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
  have heq : (x * deriv y x + (1 / 2 : ℝ) * y x) / Real.sqrt x =
      1 / (2 * Real.sqrt x) * y x + Real.sqrt x * deriv y x := by
    rw [div_eq_iff hsq]
    have h2sq : (2 * Real.sqrt x) ≠ 0 := mul_ne_zero two_ne_zero hsq
    field_simp [hsq, h2sq]
    rw [Real.sq_sqrt (le_of_lt hx)]
    ring
  rw [heq]
  exact hprod

private lemma eq_zero_on_Ioc_of_ode {y : ℝ → ℝ} (hy : Differentiable ℝ y) {a : ℝ} (ha : 0 < a)
    (hode : ∀ x ∈ Ioo 0 a, x * deriv y x + (1 / 2 : ℝ) * y x = 0) :
    ∀ x ∈ Ioc 0 a, y x = 0 := by
  let h : ℝ → ℝ := fun t => Real.sqrt t * y t
  have hcont : ContinuousOn h (Icc 0 a) :=
    (Real.continuous_sqrt.mul hy.continuous).continuousOn
  have hderiv : ∀ x ∈ Ioo 0 a, HasDerivAt h 0 x := by
    intro x hx
    have hd := hasDerivAt_sqrt_mul hy hx.1
    rw [hode x hx, zero_div] at hd
    exact hd
  have hdiff_int : DifferentiableOn ℝ h (interior (Icc 0 a)) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn h (Icc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hcont hdiff_int
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x hx).deriv]
  have hanti : AntitoneOn h (Icc 0 a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 a) hcont hdiff_int
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x hx).deriv]
  intro x hx
  have hmem0 : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.mpr (le_of_lt ha)
  have hmemx : x ∈ Icc 0 a := ⟨le_of_lt hx.1, hx.2⟩
  have hle : h 0 ≤ h x := hmono hmem0 hmemx (le_of_lt hx.1)
  have hge : h x ≤ h 0 := hanti hmem0 hmemx (le_of_lt hx.1)
  have h0 : h x = 0 := by
    have hh0 : h 0 = 0 := by simp [h]
    linarith
  have hsq : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx.1)
  exact (mul_eq_zero.mp h0).resolve_left hsq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141467.main) := by
  intro hmain
  -- Step 1: Prove ker(L) = {0} on C^∞(ℝ)
  have hker : ∀ y : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) y →
      (∀ x : ℝ, x * deriv y x + (1 / 2 : ℝ) * y x = 0) →
      ∀ x : ℝ, y x = 0 := by
    intro y hy hode x
    have hydiff : Differentiable ℝ y := hy.differentiable (by simp)
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · let z : ℝ → ℝ := fun t => y (-t)
      have hzdiff : Differentiable ℝ z := hydiff.comp differentiable_neg
      have hzode : ∀ t ∈ Ioo 0 (-x), t * deriv z t + (1 / 2 : ℝ) * z t = 0 := by
        intro t _
        have hdz : HasDerivAt z (-deriv y (-t)) t := by
          have h2 : HasDerivAt y (deriv y (-t)) (-t) := (hydiff (-t)).hasDerivAt
          have hcomp : HasDerivAt (y ∘ fun s : ℝ => -s) (deriv y (-t) * -1) t :=
            h2.comp t (hasDerivAt_neg t)
          simpa [z, Function.comp_def] using hcomp
        rw [hdz.deriv]
        have := hode (-t)
        dsimp [z]
        linarith
      have := eq_zero_on_Ioc_of_ode hzdiff (neg_pos.mpr hx) hzode (-x)
        ⟨neg_pos.mpr hx, le_rfl⟩
      simpa [z] using this
    · have := hode 0
      linarith
    · exact eq_zero_on_Ioc_of_ode hydiff hx (fun t _ => hode t) x ⟨hx, le_rfl⟩
  -- Step 2: Apply hmain to a smooth compactly supported bump function supported in [1, 3]
  let fb : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨g, hg_smooth, hg_supp, hg_eq⟩ := hmain hker fb (fb.contDiff (n := (⊤ : ℕ∞))) fb.hasCompactSupport
  have hgdiff : Differentiable ℝ g := hg_smooth.differentiable (by simp)
  -- On (0, 1), fb = 0 so g(1) = 0
  have hg1 : g 1 = 0 := by
    have hode1 : ∀ x ∈ Ioo (0 : ℝ) 1, x * deriv g x + (1 / 2 : ℝ) * g x = 0 := by
      intro x hx
      have hfb0 : fb x = 0 := by
        apply fb.zero_of_le_dist
        rw [Real.dist_eq, abs_of_neg (by linarith [hx.2])]
        change (1 : ℝ) ≤ -(x - 2)
        linarith [hx.2]
      have := hg_eq x
      linarith
    exact eq_zero_on_Ioc_of_ode hgdiff zero_lt_one hode1 1 ⟨zero_lt_one, le_rfl⟩
  -- Since g has compact support, there exists R > 3 with g R = 0
  obtain ⟨M, hM⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max 4 (M + 1)
  have hR3 : (3 : ℝ) < R := by
    have : (4 : ℝ) ≤ R := le_max_left _ _
    linarith
  have hR1 : (1 : ℝ) < R := by linarith
  have hgR : g R = 0 := by
    by_contra hne
    have hmem : R ∈ tsupport g := subset_tsupport g hne
    have hball := hM hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at hball
    have : M + 1 ≤ R := le_max_right _ _
    linarith
  -- Let h(t) = sqrt(t) * g(t); then h'(t) = -fb(t)/sqrt(t) ≤ 0 on [1, R]
  let h : ℝ → ℝ := fun t => Real.sqrt t * g t
  have hderiv : ∀ x ∈ Icc (1 : ℝ) R, HasDerivAt h (-fb x / Real.sqrt x) x := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hd := hasDerivAt_sqrt_mul hgdiff hxpos
    have hge : x * deriv g x + (1 / 2 : ℝ) * g x = -fb x := by
      have := hg_eq x
      linarith
    rw [hge] at hd
    exact hd
  have hanti : AntitoneOn h (Icc (1 : ℝ) R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 1 R)
    · exact (Real.continuous_sqrt.mul hgdiff.continuous).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr fb.nonneg) (Real.sqrt_nonneg x)
  have hh1 : h 1 = 0 := by simp [h, hg1]
  have hhR : h R = 0 := by simp [h, hgR]
  have hh_zero : ∀ x ∈ Icc (1 : ℝ) R, h x = 0 := by
    intro x hx
    have hle : h x ≤ h 1 := hanti (left_mem_Icc.mpr (le_of_lt hR1)) hx hx.1
    have hge : h R ≤ h x := hanti hx (right_mem_Icc.mpr (le_of_lt hR1)) hx.2
    linarith
  -- Hence deriv h 2 = 0, contradicting deriv h 2 = -1 / sqrt 2 < 0
  have h2mem : (2 : ℝ) ∈ Icc (1 : ℝ) R := ⟨by norm_num, by linarith⟩
  have h2eq : h =ᶠ[𝓝 (2 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (1 : ℝ) < 2) (by linarith : (2 : ℝ) < R)] with x hx
    exact hh_zero x hx
  have hd0 : deriv h 2 = 0 := by
    rw [h2eq.deriv_eq, deriv_const]
  have hdneg : deriv h 2 = -(1 / Real.sqrt 2) := by
    have hfb2 : fb 2 = 1 := fb.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    simpa [hfb2, neg_div] using (hderiv 2 h2mem).deriv
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 :=
    div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  linarith
