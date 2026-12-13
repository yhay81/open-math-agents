import OMAStatements.S_mo_290554
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open OMA.S_mo_290554 MeasureTheory

namespace OMA.P_mo_290554

/-- Cauchy-Schwarz inequality on `[a, t]` for a continuous real function. -/
theorem sq_intervalIntegral_le {a t : ℝ} (hat : a ≤ t) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc a t)) :
    (∫ s in a..t, h s) ^ 2 ≤ (t - a) * ∫ s in a..t, (h s) ^ 2 := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp
  · have hpos : 0 < t - a := sub_pos.mpr hlt
    let I := ∫ s in a..t, h s
    let c := I / (t - a)
    have hhi : IntervalIntegrable h volume a t :=
      hh.intervalIntegrable_of_Icc hat
    have hh2 : IntervalIntegrable (fun s => (h s) ^ 2) volume a t :=
      (hh.pow 2).intervalIntegrable_of_Icc hat
    have hnonneg : 0 ≤ ∫ s in a..t, (h s - c) ^ 2 :=
      intervalIntegral.integral_nonneg hat fun s _ => sq_nonneg _
    have hexpand : (fun s => (h s - c) ^ 2) =
        fun s => ((h s) ^ 2 - (2 * c) * h s) + c ^ 2 := by
      funext s; ring
    rw [hexpand] at hnonneg
    have h1 : IntervalIntegrable (fun s => (h s) ^ 2 - (2 * c) * h s) volume a t :=
      hh2.sub (hhi.const_mul (2 * c))
    have h2 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume a t :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_sub hh2 (hhi.const_mul (2 * c)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnonneg
    have hI : ∫ s in a..t, h s = I := rfl
    rw [hI] at hnonneg
    have hcalc : (t - a) * (∫ s in a..t, (h s) ^ 2) - I ^ 2 =
        (t - a) * ((∫ s in a..t, (h s) ^ 2) - 2 * c * I + (t - a) * c ^ 2) := by
      simp only [c]
      field_simp [ne_of_gt hpos]
      ring
    nlinarith

/-- 1D Poincare inequality for a `C¹` function vanishing outside `(a, b)`. -/
theorem poincare_1d {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : ∀ t, t ∉ Set.Ioo a b → g t = 0) :
    ∫ t : ℝ, (g t) ^ 2 ≤ (b - a) ^ 2 * ∫ t : ℝ, (deriv g t) ^ 2 := by
  have hg_diff : ∀ t, DifferentiableAt ℝ g t := fun t => (hg.differentiable one_ne_zero) t
  have hderiv_cont : Continuous (deriv g) := by
    have heq : deriv g = fun t => fderiv ℝ g t 1 :=
      funext fun t => ((hg_diff t).hasFDerivAt.hasDerivAt).deriv
    rw [heq]
    exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hga : g a = 0 := hsupp a (fun h => lt_irrefl a h.1)
  have hpoint : ∀ t ∈ Set.Icc a b,
      (g t) ^ 2 ≤ (b - a) * ∫ s in a..b, (deriv g s) ^ 2 := by
    intro t ht
    have hftc : ∫ s in a..t, deriv g s = g t - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (hg_diff s).hasDerivAt)
        (hderiv_cont.intervalIntegrable a t)
    rw [hga, sub_zero] at hftc
    have hcs : (g t) ^ 2 ≤ (t - a) * ∫ s in a..t, (deriv g s) ^ 2 := by
      rw [← hftc]
      exact sq_intervalIntegral_le ht.1 hderiv_cont.continuousOn
    have hmono : ∫ s in a..t, (deriv g s) ^ 2 ≤ ∫ s in a..b, (deriv g s) ^ 2 := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hderiv_cont.pow 2).intervalIntegrable (μ := volume) a t)
        ((hderiv_cont.pow 2).intervalIntegrable (μ := volume) t b)
      have hrest : 0 ≤ ∫ s in t..b, (deriv g s) ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 fun s _ => sq_nonneg _
      simp only [Pi.pow_apply] at hadd
      linarith
    have hnonneg : 0 ≤ ∫ s in a..b, (deriv g s) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
    have hta : t - a ≤ b - a := by linarith [ht.2]
    have hta0 : 0 ≤ t - a := by linarith [ht.1]
    calc (g t) ^ 2
        ≤ (t - a) * ∫ s in a..t, (deriv g s) ^ 2 := hcs
      _ ≤ (t - a) * ∫ s in a..b, (deriv g s) ^ 2 :=
          mul_le_mul_of_nonneg_left hmono hta0
      _ ≤ (b - a) * ∫ s in a..b, (deriv g s) ^ 2 :=
          mul_le_mul_of_nonneg_right hta hnonneg
  have hint_ab : ∫ t in a..b, (g t) ^ 2 ≤ (b - a) ^ 2 * ∫ s in a..b, (deriv g s) ^ 2 := by
    have hle := intervalIntegral.integral_mono_on hab
      ((hg.continuous.pow 2).intervalIntegrable (μ := volume) a b)
      intervalIntegrable_const hpoint
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    simp only [Pi.pow_apply] at hle
    linarith
  have hderiv_zero : ∀ t, t ∉ Set.Icc a b → deriv g t = 0 := by
    intro t ht
    have hopen : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
    have hev : g =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact hsupp s (fun h => hs ⟨le_of_lt h.1, le_of_lt h.2⟩)
    rw [hev.deriv_eq, deriv_const]
  have hsupp_dg : HasCompactSupport (fun t => (deriv g t) ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
      by_contra hnot
      exact ht (by dsimp only; rw [hderiv_zero t hnot]; simp)
  have hdg_int : Integrable (fun t => (deriv g t) ^ 2) volume :=
    (hderiv_cont.pow 2).integrable_of_hasCompactSupport hsupp_dg
  have hg_eq : ∫ t : ℝ, (g t) ^ 2 = ∫ t in a..b, (g t) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have h0 : g t = 0 := hsupp t (fun h => ht ⟨h.1, le_of_lt h.2⟩)
    simp [h0]
  have hdg_le : ∫ s in a..b, (deriv g s) ^ 2 ≤ ∫ s : ℝ, (deriv g s) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral hdg_int (Filter.Eventually.of_forall fun s => sq_nonneg _)
  calc ∫ t : ℝ, (g t) ^ 2
      = ∫ t in a..b, (g t) ^ 2 := hg_eq
    _ ≤ (b - a) ^ 2 * ∫ s in a..b, (deriv g s) ^ 2 := hint_ab
    _ ≤ (b - a) ^ 2 * ∫ s : ℝ, (deriv g s) ^ 2 :=
        mul_le_mul_of_nonneg_left hdg_le (sq_nonneg _)

theorem cons_eq_add_smul {n : ℕ} (x' : Fin n → ℝ) :
    (fun s : ℝ => (Fin.cons s x' : Fin (n + 1) → ℝ)) =
      fun s => Fin.cons 0 x' + s • Pi.single (0 : Fin (n + 1)) (1 : ℝ) := by
  funext s i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp

/-- Derivative of the 0th-coordinate slice `t ↦ u (Fin.cons t x')`. -/
theorem hasDerivAt_cons {n : ℕ} (x' : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Fin.cons s x' : ℝ → Fin (n + 1) → ℝ)
      (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) t := by
  rw [cons_eq_add_smul x']
  simpa using ((hasDerivAt_id t).smul_const (Pi.single (0 : Fin (n + 1)) (1 : ℝ))).const_add
    (Fin.cons (0 : ℝ) x' : Fin (n + 1) → ℝ)

theorem deriv_slice_sq_le {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (x' : Fin n → ℝ) (t : ℝ) :
    (deriv (fun s : ℝ => u (Fin.cons s x')) t) ^ 2 ≤
      ‖fderiv ℝ u (Fin.cons t x')‖ ^ 2 := by
  have hcomp : HasDerivAt (fun s : ℝ => u (Fin.cons s x'))
      (fderiv ℝ u (Fin.cons t x') (Pi.single (0 : Fin (n + 1)) (1 : ℝ))) t :=
    ((hu.differentiable one_ne_zero (Fin.cons t x')).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_cons x' t)
  rw [hcomp.deriv]
  have hle : |fderiv ℝ u (Fin.cons t x') (Pi.single (0 : Fin (n + 1)) (1 : ℝ))| ≤
      ‖fderiv ℝ u (Fin.cons t x')‖ := by
    calc |fderiv ℝ u (Fin.cons t x') (Pi.single (0 : Fin (n + 1)) (1 : ℝ))|
        = ‖fderiv ℝ u (Fin.cons t x') (Pi.single (0 : Fin (n + 1)) (1 : ℝ))‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ u (Fin.cons t x')‖ * ‖(Pi.single (0 : Fin (n + 1)) (1 : ℝ) : Fin (n + 1) → ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u (Fin.cons t x')‖ := by
            rw [Pi.norm_single, norm_one, mul_one]
  have hsq : |fderiv ℝ u (Fin.cons t x') (Pi.single (0 : Fin (n + 1)) (1 : ℝ))| ^ 2 ≤
      ‖fderiv ℝ u (Fin.cons t x')‖ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hle 2
  simpa [sq_abs] using hsq

theorem contDiff_slice {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (x' : Fin n → ℝ) :
    ContDiff ℝ 1 (fun s : ℝ => u (Fin.cons s x')) := by
  have hcons : ContDiff ℝ 1 (fun s : ℝ => (Fin.cons s x' : Fin (n + 1) → ℝ)) := by
    rw [cons_eq_add_smul x']
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  exact ContDiff.comp hu hcons

end OMA.P_mo_290554

theorem OMA.solution : type_of% @OMA.S_mo_290554.main := by
  intro n Ω hΩ
  rcases hΩ.subset_closedBall (0 : Fin (n + 1) → ℝ) with ⟨R, hR⟩
  let R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  have hΩsub : Ω ⊆ Metric.closedBall (0 : Fin (n + 1) → ℝ) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  let a : ℝ := -R' - 1
  let b : ℝ := R' + 1
  have hab : a ≤ b := by linarith
  have hCpos : 0 < b - a := by linarith
  refine ⟨b - a, hCpos, ?_⟩
  intro u hu hsupp
  -- Compact support and integrability of u^2 and ‖fderiv u‖^2
  have hcomp_tsupp : IsCompact (tsupport u) :=
    (isCompact_closedBall (0 : Fin (n + 1) → ℝ) R').of_isClosed_subset
      (isClosed_tsupport u) (hsupp.trans hΩsub)
  have hu2_supp : HasCompactSupport (fun x => (u x) ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hcomp_tsupp fun x hx =>
      subset_tsupport u (by intro h0; exact hx (by simp [h0]))
  have hdu_zero : ∀ x, x ∉ Ω → fderiv ℝ u x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport u := fun h => hx (hsupp h)
    have hev : u =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    rw [hev.fderiv_eq]
    exact fderiv_const_apply 0
  have hdu2_supp : HasCompactSupport (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hcomp_tsupp fun x hx => by
      by_contra hnot
      apply hx
      have hev : u =ᶠ[nhds x] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hnot
      dsimp only
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp
  have hu2_int : Integrable (fun x => (u x) ^ 2) volume :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport hu2_supp
  have hdu2_int : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) volume :=
    ((hu.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport hdu2_supp
  -- Replace set integrals over Ω with full integrals over ℝ^{n+1}
  have hset_u : ∫ x in Ω, (u x) ^ 2 = ∫ x, (u x) ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have h0 : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))
      simp [h0]
  have hset_du : ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 = ∫ x, ‖fderiv ℝ u x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [hdu_zero x hx]
  rw [hset_u, hset_du]
  -- Fubini via volume_preserving_piFinSuccAbove
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he_symm : ∀ (p : ℝ × (Fin n → ℝ)), e.symm p = Fin.cons p.1 p.2 := by
    intro p
    funext i
    refine Fin.cases ?_ ?_ i <;> simp [e]
  have hu2_comp : ∫ x, (u x) ^ 2 =
      ∫ p : ℝ × (Fin n → ℝ), (u (Fin.cons p.1 p.2)) ^ 2 ∂(volume.prod volume) := by
    have := hmp.symm.integral_comp' (g := fun x => (u x) ^ 2)
    simpa [he_symm] using this.symm
  have hdu2_comp : ∫ x, ‖fderiv ℝ u x‖ ^ 2 =
      ∫ p : ℝ × (Fin n → ℝ), ‖fderiv ℝ u (Fin.cons p.1 p.2)‖ ^ 2 ∂(volume.prod volume) := by
    have := hmp.symm.integral_comp' (g := fun x => ‖fderiv ℝ u x‖ ^ 2)
    simpa [he_symm] using this.symm
  have hu2_prod_int : Integrable (fun p : ℝ × (Fin n → ℝ) => (u (Fin.cons p.1 p.2)) ^ 2)
      (volume.prod volume) := by
    have := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hu2_int
    simpa [Function.comp_def, he_symm] using this
  have hdu2_prod_int : Integrable (fun p : ℝ × (Fin n → ℝ) => ‖fderiv ℝ u (Fin.cons p.1 p.2)‖ ^ 2)
      (volume.prod volume) := by
    have := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hdu2_int
    simpa [Function.comp_def, he_symm] using this
  rw [hu2_comp, hdu2_comp, integral_prod_symm _ hu2_prod_int, integral_prod_symm _ hdu2_prod_int,
    ← integral_const_mul]
  refine integral_mono_ae hu2_prod_int.integral_prod_right
    (hdu2_prod_int.integral_prod_right.const_mul ((b - a) ^ 2)) ?_
  filter_upwards [hdu2_prod_int.prod_left_ae] with x' hx'_int
  have hslice_supp : ∀ t, t ∉ Set.Ioo a b → u (Fin.cons t x') = 0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hball : Fin.cons t x' ∈ Metric.closedBall (0 : Fin (n + 1) → ℝ) R' :=
      hΩsub (hsupp hmem)
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have h0 : |t| ≤ R' := by
      have := norm_le_pi_norm (Fin.cons t x' : Fin (n + 1) → ℝ) 0
      simpa [Real.norm_eq_abs] using this.trans hball
    rw [abs_le] at h0
    exact ht ⟨by linarith, by linarith⟩
  have h1d := OMA.P_mo_290554.poincare_1d hab (OMA.P_mo_290554.contDiff_slice hu x') hslice_supp
  have hderiv_le : ∫ t : ℝ, (deriv (fun s : ℝ => u (Fin.cons s x')) t) ^ 2 ≤
      ∫ t : ℝ, ‖fderiv ℝ u (Fin.cons t x')‖ ^ 2 := by
    have hdg_cont : Continuous (fun t : ℝ => (deriv (fun s : ℝ => u (Fin.cons s x')) t) ^ 2) := by
      have hsl := OMA.P_mo_290554.contDiff_slice hu x'
      have heq : deriv (fun s : ℝ => u (Fin.cons s x')) =
          fun t => fderiv ℝ (fun s : ℝ => u (Fin.cons s x')) t 1 :=
        funext fun t => ((hsl.differentiable one_ne_zero t).hasFDerivAt.hasDerivAt).deriv
      rw [heq]
      exact ((hsl.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
    have hdg_supp : HasCompactSupport
        (fun t : ℝ => (deriv (fun s : ℝ => u (Fin.cons s x')) t) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
        by_contra hnot
        apply ht
        have hopen : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
        have hev : (fun s : ℝ => u (Fin.cons s x')) =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
          filter_upwards [hopen.mem_nhds hnot] with s hs
          exact hslice_supp s (fun h => hs ⟨le_of_lt h.1, le_of_lt h.2⟩)
        dsimp only
        rw [hev.deriv_eq, deriv_const]
        simp
    exact integral_mono (hdg_cont.integrable_of_hasCompactSupport hdg_supp) hx'_int
      (OMA.P_mo_290554.deriv_slice_sq_le hu x')
  calc ∫ t : ℝ, (u (Fin.cons t x')) ^ 2
      ≤ (b - a) ^ 2 * ∫ t : ℝ, (deriv (fun s : ℝ => u (Fin.cons s x')) t) ^ 2 := h1d
    _ ≤ (b - a) ^ 2 * ∫ t : ℝ, ‖fderiv ℝ u (Fin.cons t x')‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hderiv_le (sq_nonneg _)
