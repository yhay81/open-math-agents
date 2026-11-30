import OMAStatements.S_mo_41063
import Mathlib

/-!
Proof for MathOverflow 41063 (density of a smooth convex body at a boundary point is `1/2`).

Let `u` be the normal of the supporting hyperplane at `p`. Rescaling by `x ↦ p + r x`, the ratio
equals `vol (B ∩ K_r) / vol B` with `B` the unit ball and `K_r = {x | p + r x ∈ C}`. The sets
`K_r` are convex, increase as `r ↓ 0`, and lie in the half-space `⟪u, x⟫ ≤ 0`, whose
intersection with `B` has half the volume of `B` (reflection in `u^⊥`; hyperplanes are null).
Their union `S` is convex and its closure contains the open half-space `⟪u, x⟫ < 0`: otherwise a
separating functional gives a second supporting hyperplane at `p`, which by uniqueness is
parallel to the first, and the opposite orientation would put `C` inside a hyperplane,
contradicting the nonempty interior. Since the frontier of a convex set is null,
`vol (B ∩ S) = vol B / 2`, and continuity of measure from below gives the limit.
-/

open OMA.S_mo_41063

open MeasureTheory Set Metric Filter Topology

namespace OMA.P_mo_41063

theorem inner_reflU {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u ((ℝ ∙ u)ᗮ.reflection w) = - inner ℝ u w := by
  have h := ((ℝ ∙ u)ᗮ.reflection).inner_map_map u ((ℝ ∙ u)ᗮ.reflection w)
  rw [Submodule.reflection_reflection, Submodule.reflection_orthogonalComplement_singleton_eq_neg,
    inner_neg_left] at h
  linarith

theorem hyper_null {d : ℕ} (u c : EuclideanSpace ℝ (Fin d)) (hu : u ≠ 0) :
    volume {y : EuclideanSpace ℝ (Fin d) | inner ℝ u (y - c) = 0} = 0 := by
  have hsub : {y : EuclideanSpace ℝ (Fin d) | inner ℝ u (y - c) = 0} =
      (fun y => y - c) ⁻¹' ((ℝ ∙ u)ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
    ext y
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [hsub, (measurePreserving_sub_right volume c).measure_preimage]
  · apply Measure.addHaar_submodule
    intro h
    have : u ∈ (ℝ ∙ u)ᗮ := by rw [h]; trivial
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq] at this
    exact hu (by simpa using this)
  · exact (Submodule.closed_of_finiteDimensional _).measurableSet.nullMeasurableSet

theorem half_ball {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    volume (ball (0 : EuclideanSpace ℝ (Fin d)) ρ ∩ {y | inner ℝ u y < 0}) =
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) ρ ∩ {y | 0 < inner ℝ u y}) := by
  set R := (ℝ ∙ u)ᗮ.reflection
  have hmp : MeasurePreserving R volume volume := R.measurePreserving
  have hpre : R ⁻¹' (ball 0 ρ ∩ {y | 0 < inner ℝ u y}) =
      ball 0 ρ ∩ {y | inner ℝ u y < 0} := by
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_ball_zero_iff, mem_setOf_eq,
      LinearIsometryEquiv.norm_map, R, inner_reflU]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  rw [← hpre, hmp.measure_preimage]
  refine (measurableSet_ball.inter ?_).nullMeasurableSet
  exact measurableSet_lt measurable_const
    ((continuous_const.inner continuous_id).measurable)

/-- The closed half ball has half the measure of the ball. -/
theorem half_ball' {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : u ≠ 0) (ρ : ℝ) :
    volume (ball (0 : EuclideanSpace ℝ (Fin d)) ρ ∩ {y | inner ℝ u y ≤ 0}) =
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) ρ ∩ {y | inner ℝ u y < 0}) ∧
    volume (ball (0 : EuclideanSpace ℝ (Fin d)) ρ) =
      2 * volume (ball (0 : EuclideanSpace ℝ (Fin d)) ρ ∩ {y | inner ℝ u y < 0}) := by
  have h0 := hyper_null u 0 hu
  simp only [sub_zero] at h0
  set B := ball (0 : EuclideanSpace ℝ (Fin d)) ρ
  set N := {y : EuclideanSpace ℝ (Fin d) | inner ℝ u y < 0}
  set P := {y : EuclideanSpace ℝ (Fin d) | 0 < inner ℝ u y}
  set Z := {y : EuclideanSpace ℝ (Fin d) | inner ℝ u y = 0}
  have hle : ∀ S : Set (EuclideanSpace ℝ (Fin d)), S ⊆ B ∩ N ∪ Z →
      volume S ≤ volume (B ∩ N) := by
    intro S hS
    calc volume S ≤ volume (B ∩ N ∪ Z) := measure_mono hS
      _ ≤ volume (B ∩ N) + volume Z := measure_union_le _ _
      _ = volume (B ∩ N) := by rw [h0, add_zero]
  constructor
  · apply le_antisymm
    · apply hle
      rintro y ⟨hy1, hy2⟩
      rcases (show inner ℝ u y ≤ 0 from hy2).lt_or_eq with h | h
      · exact Or.inl ⟨hy1, h⟩
      · exact Or.inr h
    · exact measure_mono (inter_subset_inter_right _ fun y (hy : inner ℝ u y < 0) => hy.le)
  · have hNm : MeasurableSet N :=
      measurableSet_lt ((continuous_const.inner continuous_id).measurable) measurable_const
    rw [← measure_inter_add_diff B hNm, two_mul]
    congr 1
    apply le_antisymm
    · rw [half_ball u ρ]
      calc volume (B \ N) ≤ volume (B ∩ P ∪ Z) := by
            apply measure_mono
            rintro y ⟨hy1, hy2⟩
            have : 0 ≤ inner ℝ u y := not_lt.1 hy2
            rcases this.lt_or_eq with h | h
            · exact Or.inl ⟨hy1, h⟩
            · exact Or.inr h.symm
        _ ≤ volume (B ∩ P) + volume Z := measure_union_le _ _
        _ = volume (B ∩ P) := by rw [h0, add_zero]
    · rw [half_ball u ρ]
      apply measure_mono
      rintro y ⟨hy1, hy2⟩
      exact ⟨hy1, fun (h : inner ℝ u y < 0) => lt_asymm h hy2⟩


theorem key {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (hconv : Convex ℝ C)
    (hint : (interior C).Nonempty) (p u : EuclideanSpace ℝ (Fin d)) (hp : p ∈ C) (hu : u ≠ 0)
    (hCu : ∀ x ∈ C, inner ℝ u (x - p) ≤ 0)
    (huniq : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → (∀ x ∈ C, inner ℝ v (x - p) ≤ 0) →
      ∀ w, inner ℝ u w = 0 → inner ℝ v w = 0)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : Convex ℝ S) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ S)
    (hSC : ∀ x ∈ C, ∀ n : ℕ, ((n : ℝ) + 1) • (x - p) ∈ S)
    (y : EuclideanSpace ℝ (Fin d)) (hy : inner ℝ u y < 0) : y ∈ closure S := by
  by_contra hyS
  obtain ⟨f, s, hfs, hsy⟩ := geometric_hahn_banach_closed_point hS.closure isClosed_closure hyS
  have hs0 : 0 < s := by
    have := hfs 0 (subset_closure h0)
    simpa using this
  have hf : ∀ x ∈ C, f (x - p) ≤ 0 := by
    intro x hx
    by_contra hpos
    push_neg at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (s / f (x - p))
    have h1 := hfs _ (subset_closure (hSC x hx n))
    rw [map_smul, smul_eq_mul] at h1
    rw [div_lt_iff₀ hpos] at hn
    nlinarith
  set v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f with hv
  have hvf : ∀ z, inner ℝ v z = f z := fun z => InnerProductSpace.toDual_symm_apply
  have hv0 : v ≠ 0 := by
    intro h
    have := hvf y
    rw [h, inner_zero_left] at this
    linarith
  have hvC : ∀ x ∈ C, inner ℝ v (x - p) ≤ 0 := fun x hx => by rw [hvf]; exact hf x hx
  have hperp := huniq v hv0 hvC
  set l := inner ℝ u v / ‖u‖ ^ 2 with hl
  have hu2 : ‖u‖ ^ 2 ≠ 0 := by positivity
  have huw : inner ℝ u (v - l • u) = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hl]
    field_simp
    ring
  have hvw := hperp _ huw
  have hww : inner ℝ (v - l • u) (v - l • u) = 0 := by
    rw [inner_sub_left, inner_smul_left, hvw, huw]
    simp
  have hvl : v = l • u := by
    rw [inner_self_eq_zero, sub_eq_zero] at hww
    exact hww
  have hl0 : l < 0 := by
    have h1 := hvf y
    rw [hvl, inner_smul_left] at h1
    simp only [conj_trivial] at h1
    by_contra hl0
    push_neg at hl0
    nlinarith
  have hCz : C ⊆ {x | inner ℝ u (x - p) = 0} := by
    intro x hx
    have h1 := hvC x hx
    rw [hvl, inner_smul_left] at h1
    simp only [conj_trivial] at h1
    have h2 := hCu x hx
    show inner ℝ u (x - p) = 0
    nlinarith
  have hpos := isOpen_interior.measure_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) hint
  have := measure_mono (μ := volume) (interior_subset.trans hCz)
  rw [hyper_null u p hu] at this
  exact absurd this (not_le.2 hpos)


theorem final41063 :
    ∀ (d : ℕ) (C : Set (EuclideanSpace ℝ (Fin d))),
      IsCompact C → Convex ℝ C → (interior C).Nonempty →
      (∀ q ∈ frontier C, ∃! H, IsSupportingHyperplaneAt C q H) →
      ∀ p ∈ frontier C,
        Tendsto (fun r : ℝ => (volume (ball p r ∩ C)).toReal / (volume (ball p r)).toReal)
          (𝓝[>] 0) (𝓝 (1 / 2)) := by
  intro d C hcpt hconv hint hsupp p hpf
  have hp : p ∈ C := hcpt.isClosed.closure_eq ▸ frontier_subset_closure hpf
  obtain ⟨H0, ⟨u, a, hu, hH, hpH, hCa⟩, hun⟩ := hsupp p hpf
  have ha : inner ℝ u p = a := by rw [hH] at hpH; exact hpH
  have hCu : ∀ x ∈ C, inner ℝ u (x - p) ≤ 0 := fun x hx => by
    rw [inner_sub_right, ha]; linarith [hCa x hx]
  have huniq : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → (∀ x ∈ C, inner ℝ v (x - p) ≤ 0) →
      ∀ w, inner ℝ u w = 0 → inner ℝ v w = 0 := by
    intro v hv hvC w hw
    have hsup : IsSupportingHyperplaneAt C p {x | inner ℝ v x = inner ℝ v p} := by
      refine ⟨v, inner ℝ v p, hv, rfl, rfl, fun x hx => ?_⟩
      have := hvC x hx
      rw [inner_sub_right] at this
      linarith
    have heq := (hun _ hsup).trans hH
    have hmem : p + w ∈ {x | inner ℝ u x = a} := by
      show inner ℝ u (p + w) = a
      rw [inner_add_right, hw, ha, add_zero]
    rw [← heq] at hmem
    have h2 : inner ℝ v (p + w) = inner ℝ v p := hmem
    rw [inner_add_right] at h2
    linarith
  set K : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun r => {x | p + r • x ∈ C} with hK
  have hKconv : ∀ r, Convex ℝ (K r) := by
    intro r x hx y hy α β hα hβ hαβ
    show p + r • (α • x + β • y) ∈ C
    have := hconv hx hy hα hβ hαβ
    convert this using 1
    calc p + r • (α • x + β • y) = (α + β) • p + r • (α • x + β • y) := by rw [hαβ, one_smul]
      _ = α • (p + r • x) + β • (p + r • y) := by module
  have hKmono : ∀ r s, 0 < r → r ≤ s → K s ⊆ K r := by
    intro r s hr hrs x hx
    have hs : 0 < s := hr.trans_le hrs
    show p + r • x ∈ C
    have := hconv.add_smul_sub_mem hp hx (t := r / s) ⟨by positivity, (div_le_one hs).2 hrs⟩
    convert this using 1
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ r hs.ne']
  have hKu : ∀ r, 0 < r → K r ⊆ {x | inner ℝ u x ≤ 0} := by
    intro r hr x hx
    have := hCu _ hx
    rw [add_sub_cancel_left, inner_smul_right] at this
    show inner ℝ u x ≤ 0
    by_contra h
    push_neg at h
    have := mul_pos hr h
    linarith
  have hseqmono : Monotone (fun n : ℕ => K (1 / ((n : ℝ) + 1))) := by
    intro m n hmn
    apply hKmono _ _ (by positivity)
    apply one_div_le_one_div_of_le (by positivity)
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  set S := ⋃ n : ℕ, K (1 / ((n : ℝ) + 1)) with hSdef
  have hSconv : Convex ℝ S := by
    intro x hx y hy α β hα hβ hαβ
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨max m n, hKconv _ (hseqmono (le_max_left m n) hm)
      (hseqmono (le_max_right m n) hn) hα hβ hαβ⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ S :=
    mem_iUnion.2 ⟨0, show p + _ • (0 : EuclideanSpace ℝ (Fin d)) ∈ C by simpa using hp⟩
  have hSC : ∀ x ∈ C, ∀ n : ℕ, ((n : ℝ) + 1) • (x - p) ∈ S := by
    intro x hx n
    refine mem_iUnion.2 ⟨n, ?_⟩
    show p + (1 / ((n : ℝ) + 1)) • (((n : ℝ) + 1) • (x - p)) ∈ C
    rw [smul_smul, one_div, inv_mul_cancel₀ (by positivity), one_smul, add_sub_cancel]
    exact hx
  have hclos := key C hconv hint p u hp hu hCu huniq S hSconv h0 hSC
  set B := ball (0 : EuclideanSpace ℝ (Fin d)) 1 with hB
  set N := {y : EuclideanSpace ℝ (Fin d) | inner ℝ u y < 0} with hN
  have hhalf := half_ball' u hu 1
  have hBS : volume (B ∩ S) = volume (B ∩ N) := by
    apply le_antisymm
    · rw [← hhalf.1]
      apply measure_mono
      apply inter_subset_inter_right
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      exact hKu _ (by positivity) hn
    · calc volume (B ∩ N) ≤ volume (B ∩ S ∪ frontier S) := by
            apply measure_mono
            rintro y ⟨hyB, hyN⟩
            by_cases hyS : y ∈ S
            · exact Or.inl ⟨hyB, hyS⟩
            · exact Or.inr ⟨hclos y hyN, fun h => hyS (interior_subset h)⟩
        _ ≤ volume (B ∩ S) + volume (frontier S) := measure_union_le _ _
        _ = volume (B ∩ S) := by rw [hSconv.addHaar_frontier volume, add_zero]
  have hBpos : volume B ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hNfin : volume (B ∩ N) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hNpos : volume (B ∩ N) ≠ 0 := by
    intro h
    apply hBpos
    rw [hhalf.2, h, mul_zero]
  have hhalfR : (volume (B ∩ N)).toReal / (volume B).toReal = 1 / 2 := by
    have e : volume B = 2 * volume (B ∩ N) := hhalf.2
    have : (volume (B ∩ N)).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hNpos, hNfin⟩
    rw [e, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    field_simp
  have hratio : ∀ r, 0 < r → (volume (ball p r ∩ C)).toReal / (volume (ball p r)).toReal =
      (volume (B ∩ K r)).toReal / (volume B).toReal := by
    intro r hr
    have hpre : ∀ A : Set (EuclideanSpace ℝ (Fin d)),
        volume ((fun x => p + r • x) ⁻¹' A) =
          ENNReal.ofReal |(r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹| * volume A := by
      intro A
      have : (fun x : EuclideanSpace ℝ (Fin d) => p + r • x) ⁻¹' A =
          (fun x => r • x) ⁻¹' ((fun x => p + x) ⁻¹' A) := rfl
      rw [this, Measure.addHaar_preimage_smul volume hr.ne', measure_preimage_add]
    have hnb : ∀ x : EuclideanSpace ℝ (Fin d), p + r • x ∈ ball p r ↔ x ∈ B := by
      intro x
      rw [hB, mem_ball, mem_ball_zero_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      constructor
      · intro h; nlinarith [norm_nonneg x]
      · intro h; nlinarith [norm_nonneg x]
    have h1 : (fun x : EuclideanSpace ℝ (Fin d) => p + r • x) ⁻¹' (ball p r ∩ C) = B ∩ K r := by
      ext x
      simp only [mem_preimage, mem_inter_iff, hnb]
      rfl
    have h2 : (fun x : EuclideanSpace ℝ (Fin d) => p + r • x) ⁻¹' (ball p r) = B := by
      ext x
      simp only [mem_preimage, hnb]
    rw [← h1, ← h2, hpre, hpre, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_div_mul_left]
    rw [ENNReal.toReal_ofReal (abs_nonneg _)]
    have : r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≠ 0 := pow_ne_zero _ hr.ne'
    positivity
  have hmonoSeq : Monotone (fun n : ℕ => B ∩ K (1 / ((n : ℝ) + 1))) :=
    fun m n h => inter_subset_inter_right _ (hseqmono h)
  have hlim := tendsto_measure_iUnion_atTop (μ := volume) hmonoSeq
  rw [← inter_iUnion, ← hSdef, hBS] at hlim
  have hlimR : Tendsto (fun n : ℕ => (volume (B ∩ K (1 / ((n : ℝ) + 1)))).toReal /
      (volume B).toReal) atTop (𝓝 (1 / 2)) := by
    rw [← hhalfR]
    exact ((ENNReal.tendsto_toReal hNfin).comp hlim).div_const _
  rw [tendsto_order]
  constructor
  · intro a' ha'
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hlimR).1 a' ha').exists
    have hnpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hnpos] with r hr
    rw [hratio r hr.1]
    refine lt_of_lt_of_le hn ?_
    apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
    apply ENNReal.toReal_mono ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    exact measure_mono (inter_subset_inter_right _ (hKmono r _ hr.1 hr.2.le))
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [hratio r hr]
    refine lt_of_le_of_lt ?_ hb
    rw [← hhalfR]
    apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
    apply ENNReal.toReal_mono hNfin
    rw [← hhalf.1]
    exact measure_mono (inter_subset_inter_right _ (hKu r hr))

end OMA.P_mo_41063

theorem OMA.solution : type_of% @OMA.S_mo_41063.main := OMA.P_mo_41063.final41063
