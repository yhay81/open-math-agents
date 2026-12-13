import OMAStatements.S_mo_500383
import Mathlib.Analysis.Calculus.MeanValue

open OMA.S_mo_500383

namespace OMA.P_mo_500383

/-- In `SinhaCompact M n`, the unit direction `u(i, j)` satisfies
`‖x_i - x_j‖ • u(i, j) = x_i - x_j` everywhere on the closure. -/
theorem norm_smul_dir_eq {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))}
    (z : SinhaCompact M n) (p : PairIdx n) :
    ‖(z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖ •
      (z.1.2 p : EuclideanSpace ℝ (Fin m)) =
      (z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m)) := by
  let S : Set ((Fin n → M) × (PairIdx n → Sphere m)) :=
    { w | ‖(w.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (w.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖ •
            (w.2 p : EuclideanSpace ℝ (Fin m)) =
          (w.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (w.1 p.1.2 : EuclideanSpace ℝ (Fin m)) }
  have hS_closed : IsClosed S := by
    have h1 : Continuous (fun w : (Fin n → M) × (PairIdx n → Sphere m) =>
        (w.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (w.1 p.1.2 : EuclideanSpace ℝ (Fin m))) :=
      (continuous_subtype_val.comp ((continuous_apply p.1.1).comp continuous_fst)).sub
        (continuous_subtype_val.comp ((continuous_apply p.1.2).comp continuous_fst))
    have h2 : Continuous (fun w : (Fin n → M) × (PairIdx n → Sphere m) =>
        (w.2 p : EuclideanSpace ℝ (Fin m))) :=
      continuous_subtype_val.comp ((continuous_apply p).comp continuous_snd)
    exact isClosed_eq (h1.norm.smul h2) h1
  have hsub : Set.range (sinhaEmbed M n) ⊆ S := by
    rintro _ ⟨x, rfl⟩
    change ‖(x.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (x.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖ •
      (‖(x.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (x.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖⁻¹ •
        ((x.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (x.1 p.1.2 : EuclideanSpace ℝ (Fin m)))) =
      (x.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (x.1 p.1.2 : EuclideanSpace ℝ (Fin m))
    have hne : (x.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (x.1 p.1.2 : EuclideanSpace ℝ (Fin m)) ≠ 0 := by
      intro h
      exact p.2 (x.2 (Subtype.ext (sub_eq_zero.mp h)))
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
  exact closure_minimal hsub hS_closed z.2

theorem dir_eq_of_ne {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))}
    (z : SinhaCompact M n) (p : PairIdx n)
    (hne : (z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) ≠ (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))) :
    (z.1.2 p : EuclideanSpace ℝ (Fin m)) =
      ‖(z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖⁻¹ •
        ((z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))) := by
  have h := norm_smul_dir_eq z p
  have hnorm : ‖(z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) -
      (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  calc (z.1.2 p : EuclideanSpace ℝ (Fin m))
      = (‖(z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖⁻¹ *
          ‖(z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖) •
          (z.1.2 p : EuclideanSpace ℝ (Fin m)) := by rw [inv_mul_cancel₀ hnorm, one_smul]
    _ = ‖(z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖⁻¹ •
          ((z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))) := by
        rw [mul_smul, h]

theorem fderiv_injective_of_leftInverse {m : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hf : ∀ x, DifferentiableAt ℝ f x) (hg : ∀ x, DifferentiableAt ℝ g x)
    (hfg : ∀ x, g (f x) = x) (x : EuclideanSpace ℝ (Fin m)) :
    Function.Injective (fderiv ℝ f x) := by
  have hcomp : HasFDerivAt (g ∘ f)
      ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
    (hg (f x)).hasFDerivAt.comp x (hf x).hasFDerivAt
  have hid : g ∘ f = id := funext hfg
  rw [hid] at hcomp
  have heq : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ _ :=
    hcomp.unique (hasFDerivAt_id x)
  intro u v huv
  have h1 := congr_arg (fun L => L u) heq
  have h2 := congr_arg (fun L => L v) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, huv]

/-- Unnormalized induced direction vector on `SinhaCompact M n` under a `C¹` family `f`. -/
noncomputable def dirVec {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))} {Y : Type*}
    (f : Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : Y) (z : SinhaCompact M n) (p : PairIdx n) : EuclideanSpace ℝ (Fin m) :=
  if (z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) = (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m)) then
    fderiv ℝ (f y) (z.1.1 p.1.1) (z.1.2 p)
  else
    ‖(z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖⁻¹ •
      (f y (z.1.1 p.1.1) - f y (z.1.1 p.1.2))

theorem dirVec_ne_zero {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))} {Y : Type*}
    (f g : Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hf_diff : ∀ y x, DifferentiableAt ℝ (f y) x)
    (hg_diff : ∀ y x, DifferentiableAt ℝ (g y) x)
    (hfg : ∀ y x, g y (f y x) = x)
    (y : Y) (z : SinhaCompact M n) (p : PairIdx n) :
    dirVec f y z p ≠ 0 := by
  unfold dirVec
  split_ifs with heq
  · have hinj := fderiv_injective_of_leftInverse (f y) (g y) (hf_diff y) (hg_diff y) (hfg y)
      (z.1.1 p.1.1)
    intro hzero
    have hu0 : (z.1.2 p : EuclideanSpace ℝ (Fin m)) = 0 := by
      apply hinj
      rw [hzero, map_zero]
    have h1 : ‖(z.1.2 p : EuclideanSpace ℝ (Fin m))‖ = 1 := by
      have hm := (z.1.2 p).2
      rwa [Metric.mem_sphere, dist_zero_right] at hm
    rw [hu0, norm_zero] at h1
    exact zero_ne_one h1
  · have hnorm : ‖(z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) -
        (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq))
    have hdiff : f y (z.1.1 p.1.1) - f y (z.1.1 p.1.2) ≠ 0 := by
      intro hsub
      apply heq
      have hfeq : f y (z.1.1 p.1.1) = f y (z.1.1 p.1.2) := sub_eq_zero.mp hsub
      have := congr_arg (g y) hfeq
      rwa [hfg y, hfg y] at this
    exact smul_ne_zero hnorm hdiff

theorem norm_sub_nhds_bound {Y E F : Type*} [TopologicalSpace Y] [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] (h : Y × E → F) (hh : Continuous h)
    (y₀ : Y) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∃ V ∈ nhds y₀, ∃ δ > 0, ∀ y ∈ V, ∀ x ∈ Metric.ball x₀ δ,
      ‖h (y, x) - h (y₀, x₀)‖ ≤ r := by
  have hmem : h ⁻¹' Metric.ball (h (y₀, x₀)) r ∈ nhds y₀ ×ˢ nhds x₀ := by
    rw [← nhds_prod_eq]
    exact hh.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  rcases Filter.mem_prod_iff.mp hmem with ⟨V, hV, W, hW, hVW⟩
  rcases Metric.mem_nhds_iff.mp hW with ⟨δ, hδ, hball⟩
  refine ⟨V, hV, δ, hδ, fun y hy x hx => ?_⟩
  have hdist : dist (h (y, x)) (h (y₀, x₀)) < r := hVW (Set.mk_mem_prod hy (hball hx))
  rw [dist_eq_norm] at hdist
  exact le_of_lt hdist

theorem continuous_dirVec {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))} {Y : Type*}
    [TopologicalSpace Y]
    (f : Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hf_cont : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => f q.1 q.2))
    (hf_diff : ∀ y x, DifferentiableAt ℝ (f y) x)
    (hf_fderiv : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => fderiv ℝ (f q.1) q.2))
    (p : PairIdx n) :
    Continuous (fun q : Y × SinhaCompact M n => dirVec f q.1 q.2 p) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, z₀⟩
  by_cases heq : (z₀.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) = (z₀.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))
  · -- Diagonal case: use MVT on a ball around x₀
    let x₀ : EuclideanSpace ℝ (Fin m) := (z₀.1.1 p.1.1 : EuclideanSpace ℝ (Fin m))
    let L₀ := fderiv ℝ (f y₀) x₀
    let u₀ : EuclideanSpace ℝ (Fin m) := (z₀.1.2 p : EuclideanSpace ℝ (Fin m))
    have hval : dirVec f y₀ z₀ p = L₀ u₀ := by
      simp [dirVec, heq, x₀, L₀, u₀]
    rw [ContinuousAt, hval, Metric.tendsto_nhds]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    -- Continuity of fderiv at (y₀, x₀)
    obtain ⟨V₁, hV₁, δ, hδ, hVW⟩ := norm_sub_nhds_bound
      (fun q : Y × EuclideanSpace ℝ (Fin m) => fderiv ℝ (f q.1) q.2) hf_fderiv y₀ x₀ hε3
    -- Continuity of L₀ at u₀
    have hL_nhds : { u : EuclideanSpace ℝ (Fin m) | ‖L₀ u - L₀ u₀‖ < ε / 3 } ∈ nhds u₀ := by
      have hcont : ContinuousAt (fun u => ‖L₀ u - L₀ u₀‖) u₀ :=
        ((L₀.continuous.sub continuous_const).norm).continuousAt
      have h0 : ‖L₀ u₀ - L₀ u₀‖ < ε / 3 := by simp [hε3]
      exact hcont.preimage_mem_nhds (Iio_mem_nhds h0)
    -- Pull back neighborhoods to Y × SinhaCompact M n
    have hcont_x1 : Continuous (fun q : Y × SinhaCompact M n =>
        (q.2.1.1 p.1.1 : EuclideanSpace ℝ (Fin m))) :=
      continuous_subtype_val.comp ((continuous_apply p.1.1).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    have hcont_x2 : Continuous (fun q : Y × SinhaCompact M n =>
        (q.2.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))) :=
      continuous_subtype_val.comp ((continuous_apply p.1.2).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    have hcont_u : Continuous (fun q : Y × SinhaCompact M n =>
        (q.2.1.2 p : EuclideanSpace ℝ (Fin m))) :=
      continuous_subtype_val.comp ((continuous_apply p).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
    have hmem1 : { q : Y × SinhaCompact M n | q.1 ∈ V₁ } ∈ nhds (y₀, z₀) :=
      continuous_fst.continuousAt.preimage_mem_nhds hV₁
    have hmem2 : { q : Y × SinhaCompact M n |
        (q.2.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) ∈ Metric.ball x₀ δ } ∈ nhds (y₀, z₀) :=
      hcont_x1.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds x₀ hδ)
    have hmem3 : { q : Y × SinhaCompact M n |
        (q.2.1.1 p.1.2 : EuclideanSpace ℝ (Fin m)) ∈ Metric.ball x₀ δ } ∈ nhds (y₀, z₀) := by
      have hx2 : (z₀.1.1 p.1.2 : EuclideanSpace ℝ (Fin m)) = x₀ := heq.symm
      exact hcont_x2.continuousAt.preimage_mem_nhds (by rw [hx2]; exact Metric.ball_mem_nhds x₀ hδ)
    have hmem4 : (fun q : Y × SinhaCompact M n => (q.2.1.2 p : EuclideanSpace ℝ (Fin m))) ⁻¹'
        { u : EuclideanSpace ℝ (Fin m) | ‖L₀ u - L₀ u₀‖ < ε / 3 } ∈ nhds (y₀, z₀) :=
      (hcont_u.continuousAt (x := (y₀, z₀))).preimage_mem_nhds hL_nhds
    refine Filter.mem_of_superset
      (Filter.inter_mem hmem1 (Filter.inter_mem hmem2 (Filter.inter_mem hmem3 hmem4))) ?_
    rintro ⟨y, z⟩ ⟨hy, hx1, hx2, hu⟩
    have hy' : y ∈ V₁ := hy
    have hx1' : (z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) ∈ Metric.ball x₀ δ := hx1
    have hx2' : (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m)) ∈ Metric.ball x₀ δ := hx2
    have hu' : ‖L₀ (z.1.2 p : EuclideanSpace ℝ (Fin m)) - L₀ u₀‖ < ε / 3 := hu
    have hfd_bound : ∀ x ∈ Metric.ball x₀ δ, ‖fderiv ℝ (f y) x - L₀‖ ≤ ε / 3 :=
      hVW y hy'
    have hstep1 : ‖dirVec f y z p - L₀ (z.1.2 p : EuclideanSpace ℝ (Fin m))‖ ≤ ε / 3 := by
      unfold dirVec
      split_ifs with hzeq
      · have hnorm_u : ‖(z.1.2 p : EuclideanSpace ℝ (Fin m))‖ = 1 := by
          have hm := (z.1.2 p).2
          rwa [Metric.mem_sphere, dist_zero_right] at hm
        calc ‖fderiv ℝ (f y) (z.1.1 p.1.1) (z.1.2 p) - L₀ (z.1.2 p)‖
            = ‖(fderiv ℝ (f y) (z.1.1 p.1.1) - L₀) (z.1.2 p)‖ := rfl
          _ ≤ ‖fderiv ℝ (f y) (z.1.1 p.1.1) - L₀‖ * ‖(z.1.2 p : EuclideanSpace ℝ (Fin m))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (ε / 3) * 1 := by
              rw [hnorm_u]
              exact mul_le_mul_of_nonneg_right (hfd_bound _ hx1') zero_le_one
          _ = ε / 3 := mul_one _
      · let x₁ : EuclideanSpace ℝ (Fin m) := (z.1.1 p.1.1 : EuclideanSpace ℝ (Fin m))
        let x₂ : EuclideanSpace ℝ (Fin m) := (z.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))
        let gfun : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
          fun x => f y x - L₀ x
        have hg_diff : ∀ x ∈ Metric.ball x₀ δ, DifferentiableAt ℝ gfun x :=
          fun x _ => (hf_diff y x).sub L₀.differentiableAt
        have hg_fderiv : ∀ x ∈ Metric.ball x₀ δ, ‖fderiv ℝ gfun x‖ ≤ ε / 3 := by
          intro x hx
          have hsub : fderiv ℝ gfun x = fderiv ℝ (f y) x - L₀ := by
            have := (hf_diff y x).hasFDerivAt.sub (L₀.hasFDerivAt (x := x))
            exact this.fderiv
          rw [hsub]
          exact hfd_bound x hx
        have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_fderiv
          (convex_ball x₀ δ) hx2' hx1'
        have hdiff_eq : gfun x₁ - gfun x₂ = (f y x₁ - f y x₂) - L₀ (x₁ - x₂) := by
          simp only [gfun, map_sub]
          abel
        rw [hdiff_eq] at hmvt
        have hdir : (z.1.2 p : EuclideanSpace ℝ (Fin m)) = ‖x₁ - x₂‖⁻¹ • (x₁ - x₂) :=
          dir_eq_of_ne z p hzeq
        have hpos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzeq)
        have hrew : ‖x₁ - x₂‖⁻¹ • (f y x₁ - f y x₂) - L₀ (z.1.2 p : EuclideanSpace ℝ (Fin m)) =
            ‖x₁ - x₂‖⁻¹ • ((f y x₁ - f y x₂) - L₀ (x₁ - x₂)) := by
          rw [hdir, map_smul, ← smul_sub]
        change ‖‖x₁ - x₂‖⁻¹ • (f y x₁ - f y x₂) - L₀ (z.1.2 p : EuclideanSpace ℝ (Fin m))‖ ≤ ε / 3
        rw [hrew, norm_smul, norm_inv, norm_norm]
        calc ‖x₁ - x₂‖⁻¹ * ‖(f y x₁ - f y x₂) - L₀ (x₁ - x₂)‖
            ≤ ‖x₁ - x₂‖⁻¹ * ((ε / 3) * ‖x₁ - x₂‖) :=
              mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (le_of_lt hpos))
          _ = ε / 3 := by field_simp [ne_of_gt hpos]
    change dist (dirVec f y z p) (L₀ u₀) < ε
    rw [dist_eq_norm]
    calc ‖dirVec f y z p - L₀ u₀‖
        = ‖(dirVec f y z p - L₀ (z.1.2 p : EuclideanSpace ℝ (Fin m))) +
            (L₀ (z.1.2 p : EuclideanSpace ℝ (Fin m)) - L₀ u₀)‖ := by abel_nf
      _ ≤ ‖dirVec f y z p - L₀ (z.1.2 p : EuclideanSpace ℝ (Fin m))‖ +
            ‖L₀ (z.1.2 p : EuclideanSpace ℝ (Fin m)) - L₀ u₀‖ := norm_add_le _ _
      _ < ε / 3 + ε / 3 := add_lt_add_of_le_of_lt hstep1 hu'
      _ < ε := by linarith
  · -- Off-diagonal case: locally equals the manifest continuous quotient
    let hfun : Y × SinhaCompact M n → EuclideanSpace ℝ (Fin m) := fun q =>
      ‖(q.2.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (q.2.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖⁻¹ •
        (f q.1 (q.2.1.1 p.1.1) - f q.1 (q.2.1.1 p.1.2))
    have hcont_x1 : Continuous (fun q : Y × SinhaCompact M n =>
        (q.2.1.1 p.1.1 : EuclideanSpace ℝ (Fin m))) :=
      continuous_subtype_val.comp ((continuous_apply p.1.1).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    have hcont_x2 : Continuous (fun q : Y × SinhaCompact M n =>
        (q.2.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))) :=
      continuous_subtype_val.comp ((continuous_apply p.1.2).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    have hopen : IsOpen { q : Y × SinhaCompact M n |
        (q.2.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) ≠ (q.2.1.1 p.1.2 : EuclideanSpace ℝ (Fin m)) } :=
      isOpen_ne_fun hcont_x1 hcont_x2
    have hev : (fun q : Y × SinhaCompact M n => dirVec f q.1 q.2 p) =ᶠ[nhds (y₀, z₀)] hfun := by
      filter_upwards [hopen.mem_nhds heq] with q hq
      simp [dirVec, hfun, hq]
    have hh_cont : ContinuousAt hfun (y₀, z₀) := by
      have hnorm_ne : ‖(z₀.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) -
          (z₀.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
      have hinv : ContinuousAt (fun q : Y × SinhaCompact M n =>
          ‖(q.2.1.1 p.1.1 : EuclideanSpace ℝ (Fin m)) -
            (q.2.1.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖⁻¹) (y₀, z₀) :=
        ((hcont_x1.sub hcont_x2).norm.continuousAt).inv₀ hnorm_ne
      have hf1 : ContinuousAt (fun q : Y × SinhaCompact M n =>
          f q.1 (q.2.1.1 p.1.1)) (y₀, z₀) :=
        (hf_cont.comp (continuous_fst.prodMk hcont_x1)).continuousAt
      have hf2 : ContinuousAt (fun q : Y × SinhaCompact M n =>
          f q.1 (q.2.1.1 p.1.2)) (y₀, z₀) :=
        (hf_cont.comp (continuous_fst.prodMk hcont_x2)).continuousAt
      exact hinv.smul (hf1.sub hf2)
    exact hh_cont.congr hev.symm

/-- Induced ambient map on `SinhaCompact M n` from a `C¹` diffeomorphism family `f`. -/
noncomputable def liftAmbient {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))} {Y : Type*}
    (f g : Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hf_diff : ∀ y x, DifferentiableAt ℝ (f y) x)
    (hg_diff : ∀ y x, DifferentiableAt ℝ (g y) x)
    (hfg : ∀ y x, g y (f y x) = x)
    (hfM : ∀ y x, x ∈ M → f y x ∈ M)
    (y : Y) (z : SinhaCompact M n) :
    (Fin n → M) × (PairIdx n → Sphere m) :=
  (fun i => ⟨f y (z.1.1 i), hfM y _ (z.1.1 i).2⟩,
   fun p => ⟨‖dirVec f y z p‖⁻¹ • dirVec f y z p, by
     have hne := dirVec_ne_zero f g hf_diff hg_diff hfg y z p
     rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
     exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)⟩)

theorem continuous_liftAmbient {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))} {Y : Type*}
    [TopologicalSpace Y]
    (f g : Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hf_cont : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => f q.1 q.2))
    (hf_diff : ∀ y x, DifferentiableAt ℝ (f y) x)
    (hf_fderiv : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => fderiv ℝ (f q.1) q.2))
    (hg_diff : ∀ y x, DifferentiableAt ℝ (g y) x)
    (hfg : ∀ y x, g y (f y x) = x)
    (hfM : ∀ y x, x ∈ M → f y x ∈ M) :
    Continuous (fun q : Y × SinhaCompact M n =>
      liftAmbient f g hf_diff hg_diff hfg hfM q.1 q.2) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    have hxi : Continuous (fun q : Y × SinhaCompact M n =>
        (q.2.1.1 i : EuclideanSpace ℝ (Fin m))) :=
      continuous_subtype_val.comp ((continuous_apply i).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    exact hf_cont.comp (continuous_fst.prodMk hxi)
  · refine continuous_pi fun p => Continuous.subtype_mk ?_ _
    have hd : Continuous (fun q : Y × SinhaCompact M n => dirVec f q.1 q.2 p) :=
      continuous_dirVec f hf_cont hf_diff hf_fderiv p
    rw [continuous_iff_continuousAt]
    intro q
    have hne : ‖dirVec f q.1 q.2 p‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (dirVec_ne_zero f g hf_diff hg_diff hfg q.1 q.2 p)
    exact (hd.norm.continuousAt.inv₀ hne).smul hd.continuousAt

theorem liftAmbient_sinhaEmbed {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))} {Y : Type*}
    (f g : Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hf_diff : ∀ y x, DifferentiableAt ℝ (f y) x)
    (hg_diff : ∀ y x, DifferentiableAt ℝ (g y) x)
    (hfg : ∀ y x, g y (f y x) = x)
    (hfM : ∀ y x, x ∈ M → f y x ∈ M)
    (y : Y) (x : Conf M n) :
    liftAmbient f g hf_diff hg_diff hfg hfM y
        ⟨sinhaEmbed M n x, subset_closure ⟨x, rfl⟩⟩ =
      sinhaEmbed M n ⟨fun i => ⟨f y (x.1 i), hfM y _ (x.1 i).2⟩, by
        intro i j hij
        have h1 : f y (x.1 i) = f y (x.1 j) := congr_arg Subtype.val hij
        have h2 := congr_arg (g y) h1
        rw [hfg y, hfg y] at h2
        exact x.2 (Subtype.ext h2)⟩ := by
  refine Prod.ext rfl ?_
  funext p
  apply Subtype.ext
  have hne : (x.1 p.1.1 : EuclideanSpace ℝ (Fin m)) ≠ (x.1 p.1.2 : EuclideanSpace ℝ (Fin m)) := by
    intro h
    exact p.2 (x.2 (Subtype.ext h))
  have hpos : 0 < ‖(x.1 p.1.1 : EuclideanSpace ℝ (Fin m)) -
      (x.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  change ‖dirVec f y ⟨sinhaEmbed M n x, _⟩ p‖⁻¹ • dirVec f y ⟨sinhaEmbed M n x, _⟩ p =
    ‖f y (x.1 p.1.1) - f y (x.1 p.1.2)‖⁻¹ • (f y (x.1 p.1.1) - f y (x.1 p.1.2))
  have hdv : dirVec f y ⟨sinhaEmbed M n x, subset_closure ⟨x, rfl⟩⟩ p =
      ‖(x.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (x.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖⁻¹ •
        (f y (x.1 p.1.1) - f y (x.1 p.1.2)) := by
    simp [dirVec, sinhaEmbed, hne]
  rw [hdv, norm_smul, norm_inv, norm_norm, smul_smul]
  congr 1
  rw [mul_inv, inv_inv]
  field_simp [ne_of_gt hpos]

theorem liftAmbient_mem {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))} {Y : Type*}
    [TopologicalSpace Y]
    (f g : Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hf_cont : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => f q.1 q.2))
    (hf_diff : ∀ y x, DifferentiableAt ℝ (f y) x)
    (hf_fderiv : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => fderiv ℝ (f q.1) q.2))
    (hg_diff : ∀ y x, DifferentiableAt ℝ (g y) x)
    (hfg : ∀ y x, g y (f y x) = x)
    (hfM : ∀ y x, x ∈ M → f y x ∈ M)
    (y : Y) (z : SinhaCompact M n) :
    liftAmbient f g hf_diff hg_diff hfg hfM y z ∈ closure (Set.range (sinhaEmbed M n)) := by
  rw [mem_closure_iff]
  intro W hW hWz
  have hcont_y : Continuous (fun z' : SinhaCompact M n =>
      liftAmbient f g hf_diff hg_diff hfg hfM y z') :=
    (continuous_liftAmbient f g hf_cont hf_diff hf_fderiv hg_diff hfg hfM).comp
      (continuous_const.prodMk continuous_id)
  have hpre_open : IsOpen ((fun z' : SinhaCompact M n =>
      liftAmbient f g hf_diff hg_diff hfg hfM y z') ⁻¹' W) :=
    hW.preimage hcont_y
  rw [isOpen_induced_iff] at hpre_open
  rcases hpre_open with ⟨V, hV_open, hV_eq⟩
  have hzV : z.1 ∈ V := by
    have : z ∈ (Subtype.val : SinhaCompact M n → _) ⁻¹' V := by
      rw [hV_eq]
      exact hWz
    exact this
  rcases mem_closure_iff.mp z.2 V hV_open hzV with ⟨w, hwV, ⟨x, rfl⟩⟩
  refine ⟨liftAmbient f g hf_diff hg_diff hfg hfM y ⟨sinhaEmbed M n x, subset_closure ⟨x, rfl⟩⟩,
    ?_, ?_⟩
  · have : (⟨sinhaEmbed M n x, subset_closure ⟨x, rfl⟩⟩ : SinhaCompact M n) ∈
        (Subtype.val : SinhaCompact M n → _) ⁻¹' V := hwV
    rw [hV_eq] at this
    exact this
  · rw [liftAmbient_sinhaEmbed]
    exact ⟨_, rfl⟩

/-- Induced map `Y × SinhaCompact M n → SinhaCompact M n`. -/
noncomputable def liftSinha {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))} {Y : Type*}
    [TopologicalSpace Y]
    (f g : Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hf_cont : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => f q.1 q.2))
    (hf_diff : ∀ y x, DifferentiableAt ℝ (f y) x)
    (hf_fderiv : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => fderiv ℝ (f q.1) q.2))
    (hg_diff : ∀ y x, DifferentiableAt ℝ (g y) x)
    (hfg : ∀ y x, g y (f y x) = x)
    (hfM : ∀ y x, x ∈ M → f y x ∈ M)
    (y : Y) (z : SinhaCompact M n) : SinhaCompact M n :=
  ⟨liftAmbient f g hf_diff hg_diff hfg hfM y z,
    liftAmbient_mem f g hf_cont hf_diff hf_fderiv hg_diff hfg hfM y z⟩

theorem continuous_liftSinha {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))} {Y : Type*}
    [TopologicalSpace Y]
    (f g : Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hf_cont : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => f q.1 q.2))
    (hf_diff : ∀ y x, DifferentiableAt ℝ (f y) x)
    (hf_fderiv : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => fderiv ℝ (f q.1) q.2))
    (hg_diff : ∀ y x, DifferentiableAt ℝ (g y) x)
    (hfg : ∀ y x, g y (f y x) = x)
    (hfM : ∀ y x, x ∈ M → f y x ∈ M) :
    Continuous (fun q : Y × SinhaCompact M n =>
      liftSinha f g hf_cont hf_diff hf_fderiv hg_diff hfg hfM q.1 q.2) :=
  (continuous_liftAmbient f g hf_cont hf_diff hf_fderiv hg_diff hfg hfM).subtype_mk _

theorem liftSinha_leftInverse {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))} {Y : Type*}
    [TopologicalSpace Y]
    (f g : Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hf_cont : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => f q.1 q.2))
    (hf_diff : ∀ y x, DifferentiableAt ℝ (f y) x)
    (hf_fderiv : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => fderiv ℝ (f q.1) q.2))
    (hg_cont : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => g q.1 q.2))
    (hg_diff : ∀ y x, DifferentiableAt ℝ (g y) x)
    (hg_fderiv : Continuous (fun q : Y × EuclideanSpace ℝ (Fin m) => fderiv ℝ (g q.1) q.2))
    (hfg : ∀ y x, g y (f y x) = x)
    (hgf : ∀ y x, f y (g y x) = x)
    (hfM : ∀ y x, x ∈ M → f y x ∈ M)
    (hgM : ∀ y x, x ∈ M → g y x ∈ M)
    (y : Y) (z : SinhaCompact M n) :
    liftSinha g f hg_cont hg_diff hg_fderiv hf_diff hgf hgM y
      (liftSinha f g hf_cont hf_diff hf_fderiv hg_diff hfg hfM y z) = z := by
  let F : SinhaCompact M n → SinhaCompact M n :=
    fun w => liftSinha g f hg_cont hg_diff hg_fderiv hf_diff hgf hgM y
      (liftSinha f g hf_cont hf_diff hf_fderiv hg_diff hfg hfM y w)
  have hF_cont : Continuous F :=
    ((continuous_liftSinha g f hg_cont hg_diff hg_fderiv hf_diff hgf hgM).comp
      (continuous_const.prodMk continuous_id)).comp
      ((continuous_liftSinha f g hf_cont hf_diff hf_fderiv hg_diff hfg hfM).comp
        (continuous_const.prodMk continuous_id))
  have hclosed : IsClosed { w : SinhaCompact M n | F w = w } :=
    isClosed_eq hF_cont continuous_id
  -- Show the dense subset of interior configurations is contained in {w | F w = w}
  have hdense : ∀ x : Conf M n,
      F ⟨sinhaEmbed M n x, subset_closure ⟨x, rfl⟩⟩ =
        ⟨sinhaEmbed M n x, subset_closure ⟨x, rfl⟩⟩ := by
    intro x
    apply Subtype.ext
    let x' : Conf M n := ⟨fun i => ⟨f y (x.1 i), hfM y _ (x.1 i).2⟩, by
      intro i j hij
      have h1 : f y (x.1 i) = f y (x.1 j) := congr_arg Subtype.val hij
      have h2 := congr_arg (g y) h1
      rw [hfg y, hfg y] at h2
      exact x.2 (Subtype.ext h2)⟩
    have h1 : liftSinha f g hf_cont hf_diff hf_fderiv hg_diff hfg hfM y
          ⟨sinhaEmbed M n x, subset_closure ⟨x, rfl⟩⟩ =
        ⟨sinhaEmbed M n x', subset_closure ⟨x', rfl⟩⟩ :=
      Subtype.ext (liftAmbient_sinhaEmbed f g hf_diff hg_diff hfg hfM y x)
    change (liftSinha g f hg_cont hg_diff hg_fderiv hf_diff hgf hgM y
      (liftSinha f g hf_cont hf_diff hf_fderiv hg_diff hfg hfM y
        ⟨sinhaEmbed M n x, subset_closure ⟨x, rfl⟩⟩)).1 = sinhaEmbed M n x
    rw [h1]
    change liftAmbient g f hg_diff hf_diff hgf hgM y
        ⟨sinhaEmbed M n x', subset_closure ⟨x', rfl⟩⟩ = sinhaEmbed M n x
    rw [liftAmbient_sinhaEmbed]
    congr 1
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact hfg y (x.1 i)
  -- Since {w | F w = w} is closed and contains every sinhaEmbed point, it equals univ
  by_contra hne
  have hopen : IsOpen ({ w : SinhaCompact M n | F w = w }ᶜ) := hclosed.isOpen_compl
  rw [isOpen_induced_iff] at hopen
  rcases hopen with ⟨V, hV_open, hV_eq⟩
  have hzV : z.1 ∈ V := by
    have : z ∈ (Subtype.val : SinhaCompact M n → _) ⁻¹' V := by
      rw [hV_eq]
      exact hne
    exact this
  rcases mem_closure_iff.mp z.2 V hV_open hzV with ⟨w, hwV, ⟨x, rfl⟩⟩
  have : (⟨sinhaEmbed M n x, subset_closure ⟨x, rfl⟩⟩ : SinhaCompact M n) ∈
      { w : SinhaCompact M n | F w = w }ᶜ := by
    rw [← hV_eq]
    exact hwV
  exact this (hdense x)

end OMA.P_mo_500383

theorem OMA.solution : type_of% @OMA.S_mo_500383.main := by
  intro m n M a iso
  let Φ : iso.U → SinhaCompact M (n + 1) → SinhaCompact M (n + 1) :=
    OMA.P_mo_500383.liftSinha iso.φ iso.ψ iso.continuous_φ iso.diff_φ iso.continuous_fderiv_φ
      iso.diff_ψ iso.ψ_φ iso.φ_mem
  let Ψ : iso.U → SinhaCompact M (n + 1) → SinhaCompact M (n + 1) :=
    OMA.P_mo_500383.liftSinha iso.ψ iso.φ iso.continuous_ψ iso.diff_ψ iso.continuous_fderiv_ψ
      iso.diff_φ iso.φ_ψ iso.ψ_mem
  have hΦ_cont : Continuous (fun q : iso.U × SinhaCompact M (n + 1) => Φ q.1 q.2) :=
    OMA.P_mo_500383.continuous_liftSinha iso.φ iso.ψ iso.continuous_φ iso.diff_φ
      iso.continuous_fderiv_φ iso.diff_ψ iso.ψ_φ iso.φ_mem
  have hΨ_cont : Continuous (fun q : iso.U × SinhaCompact M (n + 1) => Ψ q.1 q.2) :=
    OMA.P_mo_500383.continuous_liftSinha iso.ψ iso.φ iso.continuous_ψ iso.diff_ψ
      iso.continuous_fderiv_ψ iso.diff_φ iso.φ_ψ iso.ψ_mem
  have hpr1_cont : Continuous (fun z : SinhaCompact M (n + 1) => pr1 z) :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)
  have hΦ_pr1 : ∀ (y : iso.U) (z : { z : SinhaCompact M (n + 1) // pr1 z = a }),
      pr1 (Φ y z.1) = y.1 := by
    intro y z
    apply Subtype.ext
    change iso.φ y (pr1 z.1).1 = y.1.1
    rw [z.2]
    exact iso.φ_base y
  have hΨ_pr1 : ∀ (z : { z : SinhaCompact M (n + 1) // pr1 z ∈ iso.U }),
      pr1 (Ψ ⟨pr1 z.1, z.2⟩ z.1) = a := by
    intro z
    apply Subtype.ext
    change iso.ψ ⟨pr1 z.1, z.2⟩ (pr1 z.1).1 = a.1
    have hbase : iso.φ ⟨pr1 z.1, z.2⟩ a.1 = (pr1 z.1).1 := iso.φ_base ⟨pr1 z.1, z.2⟩
    rw [← hbase, iso.ψ_φ]
  refine ⟨{
    toFun := fun p => ⟨Φ p.1 p.2.1, by rw [hΦ_pr1 p.1 p.2]; exact p.1.2⟩
    invFun := fun z => (⟨pr1 z.1, z.2⟩, ⟨Ψ ⟨pr1 z.1, z.2⟩ z.1, hΨ_pr1 z⟩)
    left_inv := fun ⟨y, z⟩ => by
      apply Prod.ext
      · apply Subtype.ext
        exact hΦ_pr1 y z
      · apply Subtype.ext
        have hy : (⟨pr1 (Φ y z.1), by rw [hΦ_pr1 y z]; exact y.2⟩ : iso.U) = y :=
          Subtype.ext (hΦ_pr1 y z)
        change Ψ ⟨pr1 (Φ y z.1), by rw [hΦ_pr1 y z]; exact y.2⟩ (Φ y z.1) = z.1
        rw [hy]
        exact OMA.P_mo_500383.liftSinha_leftInverse iso.φ iso.ψ iso.continuous_φ iso.diff_φ
          iso.continuous_fderiv_φ iso.continuous_ψ iso.diff_ψ iso.continuous_fderiv_ψ
          iso.ψ_φ iso.φ_ψ iso.φ_mem iso.ψ_mem y z.1
    right_inv := fun z => by
      apply Subtype.ext
      exact OMA.P_mo_500383.liftSinha_leftInverse iso.ψ iso.φ iso.continuous_ψ iso.diff_ψ
        iso.continuous_fderiv_ψ iso.continuous_φ iso.diff_φ iso.continuous_fderiv_φ
        iso.φ_ψ iso.ψ_φ iso.ψ_mem iso.φ_mem ⟨pr1 z.1, z.2⟩ z.1
    continuous_toFun :=
      (hΦ_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
        (fun p => by dsimp only [Function.comp_apply]; rw [hΦ_pr1 p.1 p.2]; exact p.1.2)
    continuous_invFun := by
      have h1 : Continuous (fun z : { z : SinhaCompact M (n + 1) // pr1 z ∈ iso.U } =>
          (⟨pr1 z.1, z.2⟩ : iso.U)) :=
        (hpr1_cont.comp continuous_subtype_val).subtype_mk _
      refine h1.prodMk ?_
      exact (hΨ_cont.comp (h1.prodMk continuous_subtype_val)).subtype_mk _
  }, ?_⟩
  intro y z
  exact hΦ_pr1 y z
