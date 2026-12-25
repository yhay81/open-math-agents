import OMAStatements.S_arxiv_2112_04281
import Mathlib

namespace OMA.S_arxiv_2112_04281.Proof

open Filter Topology Set

/-! ### 1. Existence of a Wilson field -/

private lemma exists_wilson : ∃ f g, IsWilson f g := by
  refine ⟨fun _ z => z, fun r z => (r - 2) ^ 2 + (z ^ 2 - 1) ^ 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_snd
  · fun_prop
  · intro _ _ _ _; ring
  · intro _ _ _ _; ring
  · intro _ _ _ _; positivity
  · intro r _ z _
    constructor
    · intro h
      have h1 : (r - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (r - 2), sq_nonneg (z ^ 2 - 1)]
      have h2 : (z ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (r - 2), sq_nonneg (z ^ 2 - 1)]
      have hr : r = 2 := by nlinarith
      have hz2 : z ^ 2 = 1 := by nlinarith
      refine ⟨hr, ?_⟩
      have : (z - 1) * (z + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h' <;> [left; right] <;> linarith
    · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num
  · norm_num

/-! ### 2. Helpers: Lipschitz bound, monotonicity, and uniqueness at zeros of `g` -/

private lemma contDiff_slice_g {f g : ℝ → ℝ → ℝ} (hw : IsWilson f g) (r : ℝ) :
    ContDiff ℝ 1 (g r) :=
  hw.smooth_g.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_slice_f {f g : ℝ → ℝ → ℝ} (hw : IsWilson f g) (r : ℝ) :
    ContDiff ℝ 1 (f r) :=
  hw.smooth_f.comp (contDiff_const.prodMk contDiff_id)

private lemma exists_lip_g {f g : ℝ → ℝ → ℝ} (hw : IsWilson f g) (r : ℝ) :
    ∃ L ≥ (0 : ℝ), ∀ x ∈ Icc (-2 : ℝ) 2, ∀ y ∈ Icc (-2 : ℝ) 2,
      |g r x - g r y| ≤ L * |x - y| := by
  have hcd := contDiff_slice_g hw r
  have hcont : ContinuousOn (fun t => |deriv (g r) t|) (Icc (-2 : ℝ) 2) :=
    (hcd.continuous_deriv le_rfl).abs.continuousOn
  obtain ⟨t0, _, ht0⟩ := isCompact_Icc.exists_isMaxOn (by norm_num : (Icc (-2 : ℝ) 2).Nonempty) hcont
  set L := |deriv (g r) t0|
  refine ⟨L, abs_nonneg _, fun x hx y hy => ?_⟩
  have hdiff : Differentiable ℝ (g r) := hcd.differentiable one_ne_zero
  have hbound : ∀ t ∈ Icc (-2 : ℝ) 2, ‖deriv (g r) t‖ ≤ L := fun t ht => by
    simpa [Real.norm_eq_abs] using ht0 ht
  have hconv : Convex ℝ (Icc (-2 : ℝ) 2) := convex_Icc _ _
  have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hdiff t).hasDerivAt.hasDerivWithinAt) hbound hy hx
  simpa [Real.norm_eq_abs] using this

private lemma orbit_mono_z {f g : ℝ → ℝ → ℝ} (hw : IsWilson f g) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 3)
    {th z : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S) (ho : IsOrbit f g r th z S) :
    MonotoneOn z S := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg hS ?_
    (fun t ht => (ho t (interior_subset ht)).2.1.mono interior_subset)
    (fun t ht => hw.nonneg_g r hr (z t) (ho t (interior_subset ht)).2.2)
  exact fun t ht => (ho t ht).2.1.continuousWithinAt

private lemma orbit_eq_of_zero_left {f g : ℝ → ℝ → ℝ} (hw : IsWilson f g)
    {r : ℝ} {th z : ℝ → ℝ} {a b c : ℝ} (hS : IsOrbit f g r th z (Icc a b))
    (hgc : g r c = 0) (hc : z b = c) (hab : a ≤ b) :
    ∀ t ∈ Icc a b, z t = c := by
  obtain ⟨L, _, hL⟩ := exists_lip_g hw r
  have hc_mem : c ∈ Icc (-2 : ℝ) 2 := hc ▸ (hS b ⟨hab, le_rfl⟩).2.2
  let w : ℝ → ℝ := fun t => (z t - c) ^ 2 * Real.exp (2 * L * t)
  have hw_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt w
        ((2 * (z t - c) * g r (z t) + 2 * L * (z t - c) ^ 2) * Real.exp (2 * L * t)) (Icc a b) t := by
    intro t ht
    have hz := (hS t ht).2.1
    have h1 : HasDerivWithinAt (fun s => (z s - c) ^ 2) (2 * (z t - c) * g r (z t)) (Icc a b) t := by
      have hsub := hz.sub_const c
      have hm := hsub.mul hsub
      exact (hm.congr (fun s _ => (sq (z s - c))) (sq (z t - c))).congr_deriv (by ring)
    have h2 : HasDerivWithinAt (fun s => Real.exp (2 * L * s))
        (Real.exp (2 * L * t) * (2 * L)) (Icc a b) t := by
      have hl : HasDerivAt (fun s : ℝ => 2 * L * s) (2 * L) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * L)
      exact (hl.exp).hasDerivWithinAt
    exact (h1.mul h2).congr_deriv (by ring)
  have hw_mono : MonotoneOn w (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (hw_deriv t ht).continuousWithinAt)
      (fun t ht => (hw_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht => ?_)
    have hzt := (hS t (interior_subset ht)).2.2
    have hlip : |g r (z t)| ≤ L * |z t - c| := by
      have := hL (z t) hzt c hc_mem
      rwa [hgc, sub_zero] at this
    have habs : - (L * (z t - c) ^ 2) ≤ (z t - c) * g r (z t) := by
      have h1 : |(z t - c) * g r (z t)| ≤ L * (z t - c) ^ 2 := by
        calc |(z t - c) * g r (z t)|
            = |z t - c| * |g r (z t)| := abs_mul _ _
          _ ≤ |z t - c| * (L * |z t - c|) := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
          _ = L * (z t - c) ^ 2 := by rw [← sq_abs]; ring
      linarith [(abs_le.1 h1).1]
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  intro t ht
  have hle : w t ≤ w b := hw_mono ht ⟨hab, le_rfl⟩ ht.2
  have hwb : w b = 0 := by simp [w, hc]
  have hnn : 0 ≤ w t := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hwt : w t = 0 := le_antisymm (hwb ▸ hle) hnn
  have hsq : (z t - c) ^ 2 = 0 := (mul_eq_zero.1 hwt).resolve_right (Real.exp_pos _).ne'
  linarith [eq_zero_of_pow_eq_zero hsq]

private lemma orbit_eq_of_zero_right {f g : ℝ → ℝ → ℝ} (hw : IsWilson f g)
    {r : ℝ} {th z : ℝ → ℝ} {a b c : ℝ} (hS : IsOrbit f g r th z (Icc a b))
    (hgc : g r c = 0) (hc : z a = c) (hab : a ≤ b) :
    ∀ t ∈ Icc a b, z t = c := by
  obtain ⟨L, _, hL⟩ := exists_lip_g hw r
  have hc_mem : c ∈ Icc (-2 : ℝ) 2 := hc ▸ (hS a ⟨le_rfl, hab⟩).2.2
  let w : ℝ → ℝ := fun t => (z t - c) ^ 2 * Real.exp (-(2 * L * t))
  have hw_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt w
        ((2 * (z t - c) * g r (z t) - 2 * L * (z t - c) ^ 2) * Real.exp (-(2 * L * t)))
        (Icc a b) t := by
    intro t ht
    have hz := (hS t ht).2.1
    have h1 : HasDerivWithinAt (fun s => (z s - c) ^ 2) (2 * (z t - c) * g r (z t)) (Icc a b) t := by
      have hsub := hz.sub_const c
      have hm := hsub.mul hsub
      exact (hm.congr (fun s _ => (sq (z s - c))) (sq (z t - c))).congr_deriv (by ring)
    have h2 : HasDerivWithinAt (fun s => Real.exp (-(2 * L * s)))
        (Real.exp (-(2 * L * t)) * (-(2 * L))) (Icc a b) t := by
      have hl : HasDerivAt (fun s : ℝ => -(2 * L * s)) (-(2 * L)) t :=
        (((hasDerivAt_id t).const_mul (2 * L)).neg).congr_deriv (by ring)
      exact (hl.exp).hasDerivWithinAt
    exact (h1.mul h2).congr_deriv (by ring)
  have hw_anti : AntitoneOn w (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => (hw_deriv t ht).continuousWithinAt)
      (fun t ht => (hw_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht => ?_)
    have hzt := (hS t (interior_subset ht)).2.2
    have hlip : |g r (z t)| ≤ L * |z t - c| := by
      have := hL (z t) hzt c hc_mem
      rwa [hgc, sub_zero] at this
    have habs : (z t - c) * g r (z t) ≤ L * (z t - c) ^ 2 := by
      have h1 : |(z t - c) * g r (z t)| ≤ L * (z t - c) ^ 2 := by
        calc |(z t - c) * g r (z t)|
            = |z t - c| * |g r (z t)| := abs_mul _ _
          _ ≤ |z t - c| * (L * |z t - c|) := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
          _ = L * (z t - c) ^ 2 := by rw [← sq_abs]; ring
      linarith [(abs_le.1 h1).2]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  intro t ht
  have hle : w t ≤ w a := hw_anti ⟨le_rfl, hab⟩ ht ht.1
  have hwa : w a = 0 := by simp [w, hc]
  have hnn : 0 ≤ w t := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hwt : w t = 0 := le_antisymm (hwa ▸ hle) hnn
  have hsq : (z t - c) ^ 2 = 0 := (mul_eq_zero.1 hwt).resolve_right (Real.exp_pos _).ne'
  linarith [eq_zero_of_pow_eq_zero hsq]

/-! ### 3. Main theorem -/

theorem solution :
    (∃ f g, IsWilson f g) ∧
    ∀ f g, IsWilson f g → ∀ r ∈ Icc (1 : ℝ) 3,
      (∀ th z T, 0 ≤ T → IsOrbit f g r th z (Icc 0 T) → z 0 = -2 → z T = 2 → r ≠ 2 ∧ th T = th 0) ∧
      (r ≠ 2 → ∃ T₀ : ℝ, ∀ th z T, 0 ≤ T → IsOrbit f g r th z (Icc 0 T) → T ≤ T₀) ∧
      (r = 2 → ∀ th z, IsOrbit f g r th z (Ici 0) → z 0 < -1 →
        (∀ t, 0 ≤ t → z t < -1) ∧ Tendsto z atTop (𝓝 (-1)) ∧ Tendsto (fun t => |th t|) atTop atTop) ∧
      (∀ th z, IsOrbit f g r th z (Ici 0) →
        ((∃ T > 0, z T = z 0 ∧ ∃ n : ℤ, th T = th 0 + 2 * Real.pi * n) ↔ r = 2 ∧ (z 0 = 1 ∨ z 0 = -1))) := by
  refine ⟨exists_wilson, fun f g hw r hr => ⟨?_, ?_, ?_, ?_⟩⟩
  · -- Part 1: Mirror-image property
    intro th z T hT ho hz0 hzT
    have hr_ne : r ≠ 2 := by
      intro hr2
      have hz_cont : ContinuousOn z (Icc 0 T) := fun t ht => (ho t ht).2.1.continuousWithinAt
      have hm1 : (-1 : ℝ) ∈ Icc (z 0) (z T) := by rw [hz0, hzT]; norm_num
      obtain ⟨t0, ht0, hzt0⟩ := intermediate_value_Icc hT hz_cont hm1
      have hsub : IsOrbit f g r th z (Icc 0 t0) :=
        fun t ht =>
          let h := ho t ⟨ht.1, ht.2.trans ht0.2⟩
          ⟨h.1.mono (Icc_subset_Icc_right ht0.2), h.2.1.mono (Icc_subset_Icc_right ht0.2), h.2.2⟩
      have hgc : g r (-1) = 0 := (hw.zero_g r hr (-1) (by norm_num)).2 ⟨hr2, Or.inr rfl⟩
      have h0eq := orbit_eq_of_zero_left hw hsub hgc hzt0 ht0.1 0 ⟨show (0 : ℝ) ≤ 0 from le_rfl, ht0.1⟩
      linarith
    refine ⟨hr_ne, ?_⟩
    have hg_pos : ∀ y ∈ Icc (-2 : ℝ) 2, 0 < g r y := fun y hy =>
      lt_of_le_of_ne (hw.nonneg_g r hr y hy) fun heq =>
        hr_ne ((hw.zero_g r hr y hy).1 heq.symm).1
    let clamp : ℝ → ℝ := fun y => max (-2) (min 2 y)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ y : ℝ, clamp y ∈ Icc (-2 : ℝ) 2 := fun y =>
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hclamp_eq : ∀ y ∈ Icc (-2 : ℝ) 2, clamp y = y := fun y hy => by
      dsimp [clamp]; rw [min_eq_right hy.2, max_eq_right hy.1]
    let q : ℝ → ℝ := fun y => f r (clamp y) / g r (clamp y)
    have hq_cont : Continuous q :=
      ((contDiff_slice_f hw r).continuous.comp hclamp_cont).div
        ((contDiff_slice_g hw r).continuous.comp hclamp_cont)
        (fun y => (hg_pos (clamp y) (hclamp_mem y)).ne')
    let H : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, q s
    have hH_deriv : ∀ y : ℝ, HasDerivAt H (q y) y := fun y =>
      intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 y)
        (hq_cont.stronglyMeasurableAtFilter _ _) hq_cont.continuousAt
    have hdiff_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => th s - H (z s)) 0 (Icc 0 T) t := by
      intro t ht
      have hth_d := (ho t ht).1
      have hz_d := (ho t ht).2.1
      have hz_mem := (ho t ht).2.2
      have hcomp := (hH_deriv (z t)).comp_hasDerivWithinAt t hz_d
      have hsub := hth_d.sub hcomp
      have hgne : g r (z t) ≠ 0 := (hg_pos (z t) hz_mem).ne'
      refine hsub.congr_deriv ?_
      dsimp [q]; rw [hclamp_eq (z t) hz_mem]; field_simp [hgne]; ring
    have hconst : th T - H (z T) = th 0 - H (z 0) := by
      have hmono : MonotoneOn (fun s => th s - H (z s)) (Icc 0 T) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
          (fun t ht => (hdiff_deriv t ht).continuousWithinAt)
          (fun t ht => (hdiff_deriv t (interior_subset ht)).mono interior_subset)
          (fun _ _ => le_rfl)
      have hanti : AntitoneOn (fun s => th s - H (z s)) (Icc 0 T) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
          (fun t ht => (hdiff_deriv t ht).continuousWithinAt)
          (fun t ht => (hdiff_deriv t (interior_subset ht)).mono interior_subset)
          (fun _ _ => le_rfl)
      exact le_antisymm (hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT) (hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT)
    have hH_symm : H 2 = H (-2) := by
      have hodd : ∀ s ∈ Icc (-2 : ℝ) 2, q (-s) = -q s := fun s hs => by
        dsimp [q]
        rw [hclamp_eq (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, hclamp_eq s hs,
            hw.odd_f r hr s hs, hw.even_g r hr s hs]
        ring
      have h1 : ∫ s in (-2 : ℝ)..0, q s = ∫ s in (0 : ℝ)..2, q (-s) := by
        have h := intervalIntegral.integral_comp_neg q (a := (0 : ℝ)) (b := 2)
        rw [neg_zero] at h
        exact h.symm
      have h2 : ∫ s in (0 : ℝ)..2, q (-s) = - ∫ s in (0 : ℝ)..2, q s := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
        exact hodd s ⟨by linarith [hs.1], hs.2⟩
      have h3 : H (-2) = - ∫ s in (-2 : ℝ)..0, q s := intervalIntegral.integral_symm (-2) 0
      dsimp [H]; linarith
    rw [hzT, hz0, hH_symm] at hconst
    linarith
  · -- Part 2: Uniform time bound for r ≠ 2
    intro hr_ne
    have hg_cont : ContinuousOn (g r) (Icc (-2 : ℝ) 2) := (contDiff_slice_g hw r).continuous.continuousOn
    obtain ⟨y0, hy0, hmin⟩ := isCompact_Icc.exists_isMinOn (by norm_num : (Icc (-2 : ℝ) 2).Nonempty) hg_cont
    set m := g r y0
    have hm_pos : 0 < m :=
      lt_of_le_of_ne (hw.nonneg_g r hr y0 hy0) fun heq =>
        hr_ne ((hw.zero_g r hr y0 hy0).1 heq.symm).1
    refine ⟨4 / m, fun th z T hT ho => ?_⟩
    have hz_inc : MonotoneOn (fun t => z t - m * t) (Icc 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        (fun t ht => ((ho t ht).2.1.sub ((hasDerivAt_id t).const_mul m).hasDerivWithinAt).continuousWithinAt)
        (fun t ht => ((ho t (interior_subset ht)).2.1.sub
          ((hasDerivAt_id t).const_mul m).hasDerivWithinAt).mono interior_subset)
        (fun t ht => ?_)
      have : m ≤ g r (z t) := hmin (ho t (interior_subset ht)).2.2
      linarith
    have hle := hz_inc ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    have hz0 := (ho 0 ⟨le_rfl, hT⟩).2.2
    have hzT := (ho T ⟨hT, le_rfl⟩).2.2
    have h4 : m * T ≤ 4 := by linarith [hz0.1, hzT.2]
    exact (le_div_iff₀ hm_pos).2 (by linarith)
  · -- Part 3: Trapped orbits for r = 2, z 0 < -1
    intro hr2 th z ho hz0
    have hz_lt : ∀ t, 0 ≤ t → z t < -1 := by
      intro t ht
      by_contra hge
      push Not at hge
      have hz_cont : ContinuousOn z (Icc 0 t) :=
        fun s hs => ((ho s hs.1).2.1.mono (fun x hx => hx.1)).continuousWithinAt
      have hm1 : (-1 : ℝ) ∈ Icc (z 0) (z t) := ⟨hz0.le, hge⟩
      obtain ⟨t0, ht0, hzt0⟩ := intermediate_value_Icc ht hz_cont hm1
      have hsub : IsOrbit f g r th z (Icc 0 t0) :=
        fun s hs =>
          let h := ho s hs.1
          ⟨h.1.mono (fun x hx => hx.1), h.2.1.mono (fun x hx => hx.1), h.2.2⟩
      have hgc : g r (-1) = 0 := (hw.zero_g r hr (-1) (by norm_num)).2 ⟨hr2, Or.inr rfl⟩
      have h0eq := orbit_eq_of_zero_left hw hsub hgc hzt0 ht0.1 0 ⟨show (0 : ℝ) ≤ 0 from le_rfl, ht0.1⟩
      linarith
    have hz_mono : MonotoneOn z (Ici 0) := orbit_mono_z hw hr (convex_Ici 0) ho
    have hz_tend : Tendsto z atTop (𝓝 (-1)) := by
      have hbdd : BddAbove (z '' Ici 0) := ⟨-1, by rintro _ ⟨t, ht, rfl⟩; exact (hz_lt t ht).le⟩
      set L := sSup (z '' Ici 0)
      have h0mem : (0 : ℝ) ∈ Ici 0 := Set.mem_Ici.2 le_rfl
      have hL_le : L ≤ -1 := csSup_le ⟨z 0, 0, h0mem, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact (hz_lt t ht).le)
      have hL_ge : -2 ≤ L :=
        (ho 0 h0mem).2.2.1.trans (le_csSup hbdd ⟨0, h0mem, rfl⟩)
      have htendL : Tendsto z atTop (𝓝 L) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨_, ⟨N, hN, rfl⟩, hnear⟩ :=
          exists_lt_of_lt_csSup (⟨z 0, 0, h0mem, rfl⟩ : (z '' Ici 0).Nonempty) (by linarith : L - ε < L)
        refine ⟨N, fun t ht => ?_⟩
        have h1 : z N ≤ z t := hz_mono hN (hN.trans ht) ht
        have h2 : z t ≤ L := le_csSup hbdd ⟨t, hN.trans ht, rfl⟩
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hL_eq : L = -1 := by
        by_contra hne
        have hL_lt : L < -1 := lt_of_le_of_ne hL_le hne
        have hg_cont : ContinuousOn (g r) (Icc (-2 : ℝ) L) :=
          (contDiff_slice_g hw r).continuous.continuousOn
        obtain ⟨y0, hy0, hmin⟩ := isCompact_Icc.exists_isMinOn
          (show (Icc (-2 : ℝ) L).Nonempty from ⟨-2, le_rfl, hL_ge⟩) hg_cont
        set m := g r y0
        have hm_pos : 0 < m :=
          lt_of_le_of_ne (hw.nonneg_g r hr y0 ⟨hy0.1, hy0.2.trans (by linarith)⟩) fun heq => by
            have := ((hw.zero_g r hr y0 ⟨hy0.1, hy0.2.trans (by linarith)⟩).1 heq.symm).2
            rcases this with h | h <;> linarith [hy0.2, hL_lt]
        let T : ℝ := 2 / m
        have hT : 0 ≤ T := by positivity
        have hinc : MonotoneOn (fun t => z t - m * t) (Icc 0 T) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
            (fun t ht => (((ho t ht.1).2.1.mono (fun x hx => hx.1)).sub
              ((hasDerivAt_id t).const_mul m).hasDerivWithinAt).continuousWithinAt)
            (fun t ht => (((ho t (interior_subset ht).1).2.1.mono (fun x hx => hx.1)).sub
              ((hasDerivAt_id t).const_mul m).hasDerivWithinAt).mono interior_subset)
            (fun t ht => ?_)
          have ht0 : 0 ≤ t := (interior_subset ht).1
          have hzle : z t ≤ L := le_csSup hbdd ⟨t, ht0, rfl⟩
          have hzg : m ≤ g r (z t) := hmin ⟨(ho t ht0).2.2.1, hzle⟩
          linarith
        have := hinc ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
        have hzT : z T ≤ -1 := (hz_lt T hT).le
        have hmz : m * T = 2 := by dsimp [T]; field_simp [hm_pos.ne']
        linarith [(ho 0 h0mem).2.2.1]
      rwa [hL_eq] at htendL
    refine ⟨hz_lt, hz_tend, ?_⟩
    have hf_ne : f r (-1) ≠ 0 := by
      rw [hr2, hw.odd_f 2 (by norm_num) 1 (by norm_num)]
      exact neg_ne_zero.2 hw.circle_f
    have hf_cont : ContinuousAt (f r) (-1) := (contDiff_slice_f hw r).continuous.continuousAt
    set c := |f r (-1)| / 2
    have hc_pos : 0 < c := by positivity
    have hcomp_tend : Tendsto (fun t => f r (z t)) atTop (𝓝 (f r (-1))) :=
      hf_cont.tendsto.comp hz_tend
    rcases lt_or_gt_of_ne hf_ne with hneg | hpos
    · have hev : ∀ᶠ t in atTop, f r (z t) ≤ -c := by
        filter_upwards [hcomp_tend.eventually (gt_mem_nhds (by
          dsimp [c]; rw [abs_of_neg hneg]; linarith : f r (-1) < -c))] with t ht
        exact ht.le
      obtain ⟨t0, ht0⟩ := Filter.eventually_atTop.1 hev
      set T0 := max t0 0
      have hanti : AntitoneOn (fun t => th t + c * t) (Ici T0) := by
        have hderiv : ∀ t ∈ Ici T0, HasDerivWithinAt (fun x => th x + c * x) (f r (z t) + c) (Ici T0) t := by
          intro t ht
          have hth : HasDerivWithinAt th (f r (z t)) (Ici T0) t :=
            (ho t (Set.mem_Ici.2 (le_trans (le_max_right _ _) ht))).1.mono (fun x hx => Set.mem_Ici.2 (le_trans (le_max_right _ _) hx))
          have hlin : HasDerivWithinAt (fun x : ℝ => c * x) c (Ici T0) t :=
            ((hasDerivAt_id t).const_mul c).hasDerivWithinAt.congr_deriv (mul_one c)
          exact hth.add hlin
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T0)
          (fun t ht => (hderiv t ht).continuousWithinAt)
          (fun t ht => (hderiv t (interior_subset ht)).mono interior_subset)
          (fun t ht => ?_)
        have := ht0 t (le_trans (le_max_left _ _) (interior_subset ht))
        linarith
      rw [Filter.tendsto_atTop]
      intro M
      filter_upwards [Filter.eventually_ge_atTop (max T0 ((M + (th T0 + c * T0)) / c))] with t ht
      have htT0 : T0 ≤ t := le_trans (le_max_left _ _) ht
      have htM : M + (th T0 + c * T0) ≤ c * t :=
        (div_le_iff₀ hc_pos).1 (le_trans (le_max_right _ _) ht) |>.trans_eq (mul_comm _ _)
      have hle := hanti (Set.mem_Ici.2 le_rfl) htT0 htT0
      calc M ≤ -th t := by linarith
        _ ≤ |th t| := neg_le_abs _
    · have hev : ∀ᶠ t in atTop, c ≤ f r (z t) := by
        filter_upwards [hcomp_tend.eventually (lt_mem_nhds (by
          dsimp [c]; rw [abs_of_pos hpos]; linarith : c < f r (-1)))] with t ht
        exact ht.le
      obtain ⟨t0, ht0⟩ := Filter.eventually_atTop.1 hev
      set T0 := max t0 0
      have hmono : MonotoneOn (fun t => th t - c * t) (Ici T0) := by
        have hderiv : ∀ t ∈ Ici T0, HasDerivWithinAt (fun x => th x - c * x) (f r (z t) - c) (Ici T0) t := by
          intro t ht
          have hth : HasDerivWithinAt th (f r (z t)) (Ici T0) t :=
            (ho t (Set.mem_Ici.2 (le_trans (le_max_right _ _) ht))).1.mono (fun x hx => Set.mem_Ici.2 (le_trans (le_max_right _ _) hx))
          have hlin : HasDerivWithinAt (fun x : ℝ => c * x) c (Ici T0) t :=
            ((hasDerivAt_id t).const_mul c).hasDerivWithinAt.congr_deriv (mul_one c)
          exact hth.sub hlin
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T0)
          (fun t ht => (hderiv t ht).continuousWithinAt)
          (fun t ht => (hderiv t (interior_subset ht)).mono interior_subset)
          (fun t ht => ?_)
        have := ht0 t (le_trans (le_max_left _ _) (interior_subset ht))
        linarith
      rw [Filter.tendsto_atTop]
      intro M
      filter_upwards [Filter.eventually_ge_atTop (max T0 ((M - (th T0 - c * T0)) / c))] with t ht
      have htT0 : T0 ≤ t := le_trans (le_max_left _ _) ht
      have htM : M - (th T0 - c * T0) ≤ c * t :=
        (div_le_iff₀ hc_pos).1 (le_trans (le_max_right _ _) ht) |>.trans_eq (mul_comm _ _)
      have hle := hmono (Set.mem_Ici.2 le_rfl) htT0 htT0
      calc M ≤ th t := by linarith
        _ ≤ |th t| := le_abs_self _
  · -- Part 4: Periodic orbits
    intro th z ho
    constructor
    · rintro ⟨T, hTpos, hzT, _⟩
      have hz_mono : MonotoneOn z (Ici 0) := orbit_mono_z hw hr (convex_Ici 0) ho
      have hconst : ∀ t ∈ Icc 0 T, z t = z 0 := fun t ht =>
        le_antisymm (hzT ▸ hz_mono ht.1 hTpos.le ht.2) (hz_mono (Set.mem_Ici.2 le_rfl) ht.1 ht.1)
      have h0mem : (0 : ℝ) ∈ Ici 0 := Set.mem_Ici.2 le_rfl
      have hd0 : HasDerivWithinAt z (g r (z 0)) (Icc 0 T) 0 :=
        (ho 0 h0mem).2.1.mono (fun x hx => hx.1)
      have hd0' : HasDerivWithinAt z 0 (Icc 0 T) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Icc 0 T) (z 0)).congr hconst (hconst 0 ⟨le_rfl, hTpos.le⟩)
      have huniq : UniqueDiffWithinAt ℝ (Icc 0 T) 0 := uniqueDiffOn_Icc hTpos 0 ⟨le_rfl, hTpos.le⟩
      have hgz0 : g r (z 0) = 0 := (hd0.derivWithin huniq).symm.trans (hd0'.derivWithin huniq)
      exact (hw.zero_g r hr (z 0) (ho 0 h0mem).2.2).1 hgz0
    · rintro ⟨hr2, hz0⟩
      have hgc : g r (z 0) = 0 := (hw.zero_g r hr (z 0) (ho 0 (Set.mem_Ici.2 le_rfl)).2.2).2 ⟨hr2, hz0⟩
      have hz_const : ∀ t, 0 ≤ t → z t = z 0 := fun t ht => by
        have hsub : IsOrbit f g r th z (Icc 0 t) :=
          fun s hs =>
            let h := ho s hs.1
            ⟨h.1.mono (fun x hx => hx.1), h.2.1.mono (fun x hx => hx.1), h.2.2⟩
        exact orbit_eq_of_zero_right hw hsub hgc rfl ht t ⟨ht, le_rfl⟩
      have hth_lin : ∀ t, 0 ≤ t → th t = th 0 + f r (z 0) * t := by
        intro t ht
        have hconst : ∀ s ∈ Icc 0 t,
            HasDerivWithinAt (fun u => th u - f r (z 0) * u) 0 (Icc 0 t) s := by
          intro s hs
          have h1 : HasDerivWithinAt th (f r (z 0)) (Icc 0 t) s := by
            rw [← hz_const s hs.1]
            exact (ho s hs.1).1.mono (fun x hx => hx.1)
          have h2 : HasDerivWithinAt (fun u => f r (z 0) * u) (f r (z 0)) (Icc 0 t) s := by
            simpa using ((hasDerivAt_id s).const_mul (f r (z 0))).hasDerivWithinAt
          exact (h1.sub h2).congr_deriv (sub_self _)
        have hmono : MonotoneOn (fun u => th u - f r (z 0) * u) (Icc 0 t) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
            (fun s hs => (hconst s hs).continuousWithinAt)
            (fun s hs => (hconst s (interior_subset hs)).mono interior_subset)
            (fun _ _ => le_rfl)
        have hanti : AntitoneOn (fun u => th u - f r (z 0) * u) (Icc 0 t) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
            (fun s hs => (hconst s hs).continuousWithinAt)
            (fun s hs => (hconst s (interior_subset hs)).mono interior_subset)
            (fun _ _ => le_rfl)
        have h := le_antisymm (hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
        linarith
      have hfr_ne : f r (z 0) ≠ 0 := by
        rw [hr2]
        rcases hz0 with h1 | hm1
        · rw [h1]; exact hw.circle_f
        · rw [hm1, hw.odd_f 2 (by norm_num) 1 (by norm_num)]; exact neg_ne_zero.2 hw.circle_f
      set T := 2 * Real.pi / |f r (z 0)|
      have hTpos : 0 < T := by positivity
      refine ⟨T, hTpos, hz_const T hTpos.le, ?_⟩
      rcases lt_or_gt_of_ne hfr_ne with hneg | hpos
      · refine ⟨-1, ?_⟩
        rw [hth_lin T hTpos.le]
        dsimp [T]; rw [abs_of_neg hneg]; field_simp [hneg.ne]; ring
      · refine ⟨1, ?_⟩
        rw [hth_lin T hTpos.le]
        dsimp [T]; rw [abs_of_pos hpos]; field_simp [hpos.ne']; ring

end OMA.S_arxiv_2112_04281.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04281.main :=
  OMA.S_arxiv_2112_04281.Proof.solution
