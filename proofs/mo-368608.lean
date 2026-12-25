import OMAStatements.S_mo_368608
import Mathlib

open MeasureTheory Set Function Topology Filter
open scoped ENNReal

private lemma mo368608_no_atoms {X : Type*} [MetricSpace X] [Infinite X]
    [MeasurableSpace X] [BorelSpace X] (T : X → X)
    (hT_dens : ∀ x, DenseRange fun n : ℕ => T^[n] x)
    (μ : Measure X) [IsProbabilityMeasure μ] (hT_mp : MeasurePreserving T μ μ) (x : X) :
    μ {x} = 0 := by
  have hinj : Injective fun n : ℕ => T^[n] x := by
    classical
    intro i j hij
    by_contra hne
    have hcases : i < j ∨ j < i := lt_or_gt_of_ne hne
    have hcyc : ∃ a b : ℕ, a < b ∧ T^[a] x = T^[b] x :=
      hcases.elim (fun h => ⟨i, j, h, hij⟩) (fun h => ⟨j, i, h, hij.symm⟩)
    obtain ⟨a, b, hlt, hab⟩ := hcyc
    have hmem : ∀ n : ℕ, T^[n] x ∈ ((Finset.range b).image fun k => T^[k] x : Set X) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn : n < b
        · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)
        · have hnb : b ≤ n := le_of_not_gt hn
          have hsub : n - b + a < n := by omega
          have heq : T^[n] x = T^[n - b + a] x := by
            conv_lhs => rw [show n = (n - b) + b by omega]
            rw [Function.iterate_add_apply, ← hab, ← Function.iterate_add_apply]
          rw [heq]
          exact ih _ hsub
    have hS_closed : IsClosed (((Finset.range b).image fun k => T^[k] x : Finset X) : Set X) :=
      Finset.finite_toSet _ |>.isClosed
    have hrange_sub : range (fun n : ℕ => T^[n] x) ⊆
        ((Finset.range b).image fun k => T^[k] x : Set X) := by
      rintro _ ⟨n, rfl⟩; exact hmem n
    have huniv_sub : (univ : Set X) ⊆ ((Finset.range b).image fun k => T^[k] x : Set X) := by
      rw [← (hT_dens x).closure_range]
      exact hS_closed.closure_subset_iff.mpr hrange_sub
    have hfin : (univ : Set X).Finite := (Finset.finite_toSet _).subset huniv_sub
    exact (Set.infinite_univ (α := X)) hfin
  have hstep : ∀ y : X, μ {y} ≤ μ {T y} := by
    intro y
    calc μ {y} ≤ μ (T ⁻¹' {T y}) := measure_mono (by intro z hz; simp_all)
      _ = μ {T y} := hT_mp.measure_preimage (measurableSet_singleton (T y)).nullMeasurableSet
  have hmono : ∀ n : ℕ, μ {x} ≤ μ {T^[n] x} := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hstep (T^[n] x))
  have hdisj : Pairwise (Disjoint on fun n : ℕ => ({T^[n] x} : Set X)) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr (hinj.ne hij)
  have htsum_le : ∑' n : ℕ, μ {T^[n] x} ≤ 1 := by
    rw [← measure_iUnion hdisj (fun n => measurableSet_singleton _)]
    calc μ (⋃ n : ℕ, {T^[n] x}) ≤ μ univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  by_contra hne0
  have htop : ∑' _ : ℕ, μ {x} = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hne0
  have hle : ∑' _ : ℕ, μ {x} ≤ ∑' n : ℕ, μ {T^[n] x} := ENNReal.tsum_le_tsum hmono
  rw [htop] at hle
  exact ENNReal.one_ne_top (top_le_iff.mp (hle.trans htsum_le))

private lemma mo368608_exists_small_closedBall {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hno : ∀ x, μ {x} = 0) (x : X) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ μ (Metric.closedBall x r) < c := by
  have hinter : (⋂ k : ℕ, Metric.closedBall x (1 / ((k : ℝ) + 1))) = {x} := by
    ext y
    simp only [mem_iInter, Metric.mem_closedBall, mem_singleton_iff]
    constructor
    · intro h
      by_contra hy
      have hd : 0 < dist y x := dist_pos.mpr hy
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd
      linarith [h k]
    · rintro rfl k; rw [dist_self]; positivity
  have htend : Tendsto (fun k : ℕ => μ (Metric.closedBall x (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    rw [← hno x, ← hinter]
    refine tendsto_measure_iInter_atTop (fun k => Metric.isClosed_closedBall.nullMeasurableSet) ?_ ?_
    · intro i j hij y hy
      simp only [Metric.mem_closedBall] at hy ⊢
      exact hy.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))
    · exact ⟨0, ne_top_of_le_ne_top ENNReal.one_ne_top (by calc μ _ ≤ μ univ := measure_mono (subset_univ _)
                                                               _ = 1 := measure_univ)⟩
  have hev := (tendsto_order.mp htend).2 c hc
  obtain ⟨k, hk⟩ := hev.exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩

private lemma mo368608_split_level {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hno : ∀ x, μ {x} = 0) (S : Set X) (hSc : IsClosed S) (hpos : 0 < (μ S).toReal) :
    ∃ K₁ K₂ : Set X, IsClosed K₁ ∧ IsClosed K₂ ∧ K₁ ⊆ S ∧ K₂ ⊆ S ∧ Disjoint K₁ K₂ ∧
      (μ S).toReal / 3 ≤ (μ K₁).toReal ∧ (μ S).toReal / 3 ≤ (μ K₂).toReal := by
  set c : ℝ := (μ S).toReal / 3 with hc_def
  have hc_pos : 0 < c := by positivity
  have hS_ne_top : μ S ≠ ⊤ := measure_ne_top μ S
  have hball : ∀ x : X, ∃ r : ℝ, 0 < r ∧ μ (Metric.closedBall x r) < ENNReal.ofReal c :=
    fun x => mo368608_exists_small_closedBall μ hno x (ENNReal.ofReal_pos.mpr hc_pos)
  choose r hr_pos hr_lt using hball
  obtain ⟨t, ht⟩ := hSc.isCompact.elim_finite_subcover (fun x => Metric.ball x (r x))
    (fun x => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
  let l : List X := t.toList
  let A : ℕ → Set X := fun m => S ∩ ⋃ x ∈ l.take m, Metric.closedBall x (r x)
  have hA_closed : ∀ m, IsClosed (A m) := fun m =>
    hSc.inter ((l.take m).finite_toSet.isClosed_biUnion fun x _ => Metric.isClosed_closedBall)
  have hA_sub : ∀ m, A m ⊆ S := fun _ => inter_subset_left
  have hA0 : A 0 = ∅ := by simp [A]
  have hAlen : A l.length = S := by
    ext y; simp only [A, List.take_length, mem_inter_iff, mem_iUnion]
    refine ⟨fun h => h.1, fun hy => ⟨hy, ?_⟩⟩
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht hy)
    exact ⟨x, Finset.mem_toList.mpr hxt, Metric.ball_subset_closedBall hyx⟩
  have hex : ∃ m : ℕ, c ≤ (μ (A m)).toReal :=
    ⟨l.length, by rw [hAlen]; linarith⟩
  let m := Nat.find hex
  have hm_ge : c ≤ (μ (A m)).toReal := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    push Not at hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_le_zero hm0
    have hge0 := hm_ge; rw [hm_eq, hA0, measure_empty, ENNReal.toReal_zero] at hge0
    linarith
  have hm_lt_len : m ≤ l.length := by
    exact Nat.find_min' hex (by rw [hAlen]; linarith)
  have hprev_lt : (μ (A (m - 1))).toReal < c :=
    lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))
  have hstep_sub : A m ⊆ A (m - 1) ∪ Metric.closedBall (l[m - 1]'(by omega)) (r (l[m - 1]'(by omega))) := by
    intro y hy
    rcases hy with ⟨hyS, hyU⟩
    rw [mem_iUnion₂] at hyU
    obtain ⟨x, hxm, hyx⟩ := hyU
    have htake : l.take m = l.take (m - 1) ++ [l[m - 1]'(by omega)] := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      exact List.take_succ_eq_append_getElem (by omega)
    rw [htake, List.mem_append, List.mem_singleton] at hxm
    rcases hxm with hx1 | rfl
    · exact Or.inl ⟨hyS, mem_iUnion₂.mpr ⟨x, hx1, hyx⟩⟩
    · exact Or.inr hyx
  have hAm_lt : (μ (A m)).toReal < 2 * c := by
    have h1 : μ (A m) ≤ μ (A (m - 1)) + μ (Metric.closedBall (l[m - 1]'(by omega)) (r (l[m - 1]'(by omega)))) :=
      (measure_mono hstep_sub).trans (measure_union_le _ _)
    have h2 : (μ (A m)).toReal ≤ (μ (A (m - 1))).toReal +
        (μ (Metric.closedBall (l[m - 1]'(by omega)) (r (l[m - 1]'(by omega))))).toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) h1
      rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at this
    have h3 : (μ (Metric.closedBall (l[m - 1]'(by omega)) (r (l[m - 1]'(by omega))))).toReal < c := by
      have := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).mp (hr_lt (l[m - 1]'(by omega)))
      exact this
    linarith
  let K₁ : Set X := A m
  have hK₁_closed : IsClosed K₁ := hA_closed m
  have hdiff_gt : ENNReal.ofReal c < μ (S \ K₁) := by
    have heq : μ (S \ K₁) = μ S - μ K₁ :=
      measure_sdiff (hA_sub m) hK₁_closed.nullMeasurableSet (measure_ne_top μ K₁)
    rw [ENNReal.ofReal_lt_iff_lt_toReal hc_pos.le (measure_ne_top μ _), heq,
      ENNReal.toReal_sub_of_le (measure_mono (hA_sub m)) hS_ne_top]
    linarith
  let F : ℕ → Set X := fun k => {x ∈ S | ∀ y ∈ K₁, 1 / ((k : ℝ) + 1) ≤ dist x y}
  have hF_closed : ∀ k, IsClosed (F k) := fun k => by
    have : F k = S ∩ ⋂ y ∈ K₁, {x : X | 1 / ((k : ℝ) + 1) ≤ dist x y} := by
      ext x; simp [F]
    rw [this]
    exact hSc.inter (isClosed_biInter fun y _ => isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hF_mono : Monotone F := fun i j hij x hx =>
    ⟨hx.1, fun y hy => (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)).trans (hx.2 y hy)⟩
  have hF_union : (⋃ k : ℕ, F k) = S \ K₁ := by
    ext x
    simp only [mem_iUnion, Set.mem_sdiff, F, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hxS, hdist⟩
      refine ⟨hxS, fun hxK => ?_⟩
      have := hdist x hxK
      rw [dist_self] at this
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    · rintro ⟨hxS, hxK⟩
      obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hK₁_closed.isOpen_compl x hxK
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine ⟨k, hxS, fun y hy => ?_⟩
      by_contra hlt
      push Not at hlt
      exact hball_sub (Metric.mem_ball.mpr (by rw [dist_comm]; exact hlt.trans hk)) hy
  have htend : Tendsto (fun k : ℕ => μ (F k)) atTop (𝓝 (μ (S \ K₁))) := by
    rw [← hF_union]
    exact tendsto_measure_iUnion_atTop hF_mono
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).1 _ hdiff_gt).exists
  have hK₂_ge : c ≤ (μ (F k)).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal hc_pos.le (measure_ne_top μ _)).mp hk |>.le
  have hdisj : Disjoint K₁ (F k) := by
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    have := hx2.2 x hx1
    rw [dist_self] at this
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  exact ⟨K₁, F k, hK₁_closed, hF_closed k, hA_sub m, fun _ hx => hx.1, hdisj, hm_ge, hK₂_ge⟩

private noncomputable def mo368608_diag {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (h : X → ℝ) : ℝ :=
  ((μ.prod μ) {q : X × X | h q.1 = h q.2}).toReal

private lemma mo368608_diag_step {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hno : ∀ x, μ {x} = 0) (p : X) (h : X → ℝ)
    (hh_cont : Continuous h) (hh_p : h p = 0) (hh_ge : ∀ x, dist x p ≤ h x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h' : X → ℝ, Continuous h' ∧ h' p = 0 ∧ (∀ x, dist x p ≤ h' x) ∧
      (∀ x, |h' x - h x| ≤ ε) ∧
      mo368608_diag μ h' ≤ mo368608_diag μ h - (2 / 9) * (mo368608_diag μ h) ^ 2 := by
  by_cases hD0 : mo368608_diag μ h = 0
  · refine ⟨h, hh_cont, hh_p, hh_ge, fun x => by simp [hε.le], ?_⟩
    simp [hD0]
  set D : ℝ := mo368608_diag μ h with hD_def
  have hD_pos : 0 < D := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hD0)
  have hmeas_eq : MeasurableSet {q : X × X | h q.1 = h q.2} :=
    measurableSet_eq_fun (hh_cont.measurable.comp measurable_fst)
      (hh_cont.measurable.comp measurable_snd)
  have hfiber_eq : ∀ x : X, Prod.mk x ⁻¹' {q : X × X | h q.1 = h q.2} = {y : X | h y = h x} := by
    intro x; ext y; simp [eq_comm]
  have hf_meas : Measurable (fun x : X => μ {y : X | h y = h x}) := by
    have h1 : Measurable (fun x : X => μ (Prod.mk x ⁻¹' {q : X × X | h q.1 = h q.2})) :=
      measurable_measure_prodMk_left hmeas_eq
    simpa [hfiber_eq] using h1
  have hD_int : ∫ x : X, (μ {y : X | h y = h x}).toReal ∂μ = D := by
    have hprod : (μ.prod μ) {q : X × X | h q.1 = h q.2} = ∫⁻ x : X, μ {y : X | h y = h x} ∂μ := by
      rw [Measure.prod_apply hmeas_eq]
      simp [hfiber_eq]
    rw [hD_def, mo368608_diag, hprod, integral_toReal hf_meas.aemeasurable
      (ae_of_all _ fun _ => measure_lt_top μ _)]
  have hex_r : ∃ r : ℝ, D ≤ (μ {y : X | h y = r}).toReal := by
    by_contra hall
    push Not at hall
    have hg_pos : ∀ x : X, 0 < D - (μ {y : X | h y = h x}).toReal :=
      fun x => sub_pos.mpr (hall (h x))
    have hf_int : Integrable (fun x : X => (μ {y : X | h y = h x}).toReal) μ := by
      refine Integrable.of_bound hf_meas.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      calc (μ {y : X | h y = h x}).toReal ≤ (μ univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))
        _ = 1 := by simp
    have hg_int : Integrable (fun x : X => D - (μ {y : X | h y = h x}).toReal) μ :=
      (integrable_const D).sub hf_int
    have hpos_int : 0 < ∫ x : X, (D - (μ {y : X | h y = h x}).toReal) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg (fun x => (hg_pos x).le) hg_int]
      have hsupp : Function.support (fun x : X => D - (μ {y : X | h y = h x}).toReal) = univ := by
        ext x; simp [(hg_pos x).ne']
      rw [hsupp, measure_univ]; exact zero_lt_one
    rw [integral_sub (integrable_const D) hf_int, integral_const, probReal_univ, one_smul, hD_int] at hpos_int
    linarith
  obtain ⟨r, hr⟩ := hex_r
  let S : Set X := {y : X | h y = r}
  have hSc : IsClosed S := isClosed_eq hh_cont continuous_const
  have hp_not_S : p ∉ S := by
    intro hpS
    have hr0 : r = 0 := by rw [← hpS, hh_p]
    have hS_sub : S ⊆ {p} := by
      intro x hx
      have hx0 : h x = 0 := by rw [hx, hr0]
      have hd0 : dist x p ≤ 0 := (hh_ge x).trans hx0.le
      exact dist_eq_zero.mp (le_antisymm hd0 dist_nonneg)
    have hμS0 : μ S = 0 := le_antisymm ((measure_mono hS_sub).trans (hno p).le) bot_le
    have : (μ S).toReal = 0 := by simp [hμS0]
    linarith
  obtain ⟨K₁, K₂, hK₁c, hK₂c, hK₁S, hK₂S, hdisj, hμK₁, hμK₂⟩ :=
    mo368608_split_level μ hno S hSc (lt_of_lt_of_le hD_pos hr)
  have hA_closed : IsClosed (K₁ ∪ {p}) := hK₁c.union isClosed_singleton
  have hAB_disj : Disjoint (K₁ ∪ {p}) K₂ := by
    rw [disjoint_union_left]
    exact ⟨hdisj, disjoint_singleton_left.mpr (fun hpK₂ => hp_not_S (hK₂S hpK₂))⟩
  obtain ⟨φ₀, hφ₀_zero, hφ₀_one, hφ₀_mem⟩ :=
    exists_continuous_zero_one_of_isClosed hA_closed hK₂c hAB_disj
  let φ : X → ℝ := fun x => ε * φ₀ x
  have hφ_cont : Continuous φ := continuous_const.mul φ₀.continuous
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x => mul_nonneg hε.le (hφ₀_mem x).1
  have hφ_le : ∀ x, φ x ≤ ε := fun x => by
    calc ε * φ₀ x ≤ ε * 1 := mul_le_mul_of_nonneg_left (hφ₀_mem x).2 hε.le
      _ = ε := mul_one ε
  have hφ_p : φ p = 0 := by
    simp [φ, hφ₀_zero (Or.inr rfl)]
  have hφ_K₁ : ∀ x ∈ K₁, φ x = 0 := fun x hx => by
    simp [φ, hφ₀_zero (Or.inl hx)]
  have hφ_K₂ : ∀ x ∈ K₂, φ x = ε := fun x hx => by
    simp [φ, hφ₀_one hx]
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hν_univ : ν univ = 1 := by
    simp [ν, Real.volume_Icc]
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  let E : Set (ℝ × (X × X)) := {w | h w.2.1 + w.1 * φ w.2.1 = h w.2.2 + w.1 * φ w.2.2}
  have hE_meas : MeasurableSet E := by
    refine measurableSet_eq_fun ?_ ?_
    · exact (hh_cont.measurable.comp (measurable_fst.comp measurable_snd)).add
        (measurable_fst.mul (hφ_cont.measurable.comp (measurable_fst.comp measurable_snd)))
    · exact (hh_cont.measurable.comp (measurable_snd.comp measurable_snd)).add
        (measurable_fst.mul (hφ_cont.measurable.comp (measurable_snd.comp measurable_snd)))
  have htonelli : ∫⁻ t : ℝ, (μ.prod μ) {q : X × X | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} ∂ν =
      (μ.prod μ) {q : X × X | h q.1 = h q.2 ∧ φ q.1 = φ q.2} := by
    have h1 : (ν.prod (μ.prod μ)) E =
        ∫⁻ t : ℝ, (μ.prod μ) {q : X × X | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} ∂ν := by
      rw [Measure.prod_apply hE_meas]; rfl
    have h2 : (ν.prod (μ.prod μ)) E =
        ∫⁻ q : X × X, ν {t : ℝ | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} ∂(μ.prod μ) := by
      rw [Measure.prod_apply_symm hE_meas]; rfl
    rw [← h1, h2]
    have hslice : ∀ q : X × X, ν {t : ℝ | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} =
        ({q : X × X | h q.1 = h q.2 ∧ φ q.1 = φ q.2}).indicator (fun _ => (1 : ℝ≥0∞)) q := by
      intro q
      by_cases hcond : h q.1 = h q.2 ∧ φ q.1 = φ q.2
      · rw [Set.indicator_of_mem (show q ∈ {q : X × X | h q.1 = h q.2 ∧ φ q.1 = φ q.2} from hcond)]
        have : {t : ℝ | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} = univ := by
          ext t; simp [hcond.1, hcond.2]
        rw [this, hν_univ]
      · rw [Set.indicator_of_notMem (show q ∉ {q : X × X | h q.1 = h q.2 ∧ φ q.1 = φ q.2} from hcond)]
        by_cases hφeq : φ q.1 = φ q.2
        · have hheq : h q.1 ≠ h q.2 := fun hh => hcond ⟨hh, hφeq⟩
          have : {t : ℝ | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} = ∅ := by
            ext t; simp [hφeq, hheq]
          simp [this]
        · have hsub : {t : ℝ | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} ⊆
              {(h q.2 - h q.1) / (φ q.1 - φ q.2)} := by
            intro t ht
            simp only [mem_ofPred_eq, mem_singleton_iff] at ht ⊢
            have hne : φ q.1 - φ q.2 ≠ 0 := sub_ne_zero.mpr hφeq
            exact eq_div_of_mul_eq hne (by linarith)
          exact le_antisymm ((measure_mono hsub).trans (by
            calc ν {(h q.2 - h q.1) / (φ q.1 - φ q.2)}
                ≤ volume {(h q.2 - h q.1) / (φ q.1 - φ q.2)} := Measure.restrict_le_self _
              _ = 0 := Real.volume_singleton)) bot_le
    have hB_meas : MeasurableSet {q : X × X | h q.1 = h q.2 ∧ φ q.1 = φ q.2} :=
      hmeas_eq.inter (measurableSet_eq_fun (hφ_cont.measurable.comp measurable_fst)
        (hφ_cont.measurable.comp measurable_snd))
    simp_rw [hslice]
    rw [lintegral_indicator_const hB_meas, one_mul]
  let A : Set (X × X) := {q | h q.1 = h q.2}
  let B : Set (X × X) := {q | h q.1 = h q.2 ∧ φ q.1 = φ q.2}
  have hB_meas : MeasurableSet B :=
    hmeas_eq.inter (measurableSet_eq_fun (hφ_cont.measurable.comp measurable_fst)
      (hφ_cont.measurable.comp measurable_snd))
  have hB_le : (μ.prod μ) B ≤ ENNReal.ofReal (D - (2 / 9) * D ^ 2) := by
    have hsub : B ∪ (K₁ ×ˢ K₂ ∪ K₂ ×ˢ K₁) ⊆ A := by
      rintro q (hq | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hq.1
      · simp [A, show h q.1 = r from hK₁S h1, show h q.2 = r from hK₂S h2]
      · simp [A, show h q.1 = r from hK₂S h1, show h q.2 = r from hK₁S h2]
    have hd1 : Disjoint B (K₁ ×ˢ K₂ ∪ K₂ ×ˢ K₁) := by
      refine disjoint_left.mpr ?_
      rintro q hq (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have := hq.2; rw [hφ_K₁ _ h1, hφ_K₂ _ h2] at this; linarith
      · have := hq.2; rw [hφ_K₂ _ h1, hφ_K₁ _ h2] at this; linarith
    have hd2 : Disjoint (K₁ ×ˢ K₂) (K₂ ×ˢ K₁) := by
      refine disjoint_left.mpr fun q h1 h2 => disjoint_left.mp hdisj h1.1 h2.1
    have hK_meas1 : MeasurableSet (K₁ ×ˢ K₂) := hK₁c.measurableSet.prod hK₂c.measurableSet
    have hK_meas2 : MeasurableSet (K₂ ×ˢ K₁) := hK₂c.measurableSet.prod hK₁c.measurableSet
    have hsum_le : (μ.prod μ) B + μ K₁ * μ K₂ + μ K₂ * μ K₁ ≤ (μ.prod μ) A := by
      calc (μ.prod μ) B + μ K₁ * μ K₂ + μ K₂ * μ K₁
          = (μ.prod μ) B + ((μ.prod μ) (K₁ ×ˢ K₂) + (μ.prod μ) (K₂ ×ˢ K₁)) := by
            rw [Measure.prod_prod, Measure.prod_prod, add_assoc]
        _ = (μ.prod μ) B + (μ.prod μ) (K₁ ×ˢ K₂ ∪ K₂ ×ˢ K₁) := by
            rw [measure_union hd2 hK_meas2]
        _ = (μ.prod μ) (B ∪ (K₁ ×ˢ K₂ ∪ K₂ ×ˢ K₁)) := by
            rw [measure_union hd1 (hK_meas1.union hK_meas2)]
        _ ≤ (μ.prod μ) A := measure_mono hsub
    have hreal : ((μ.prod μ) B).toReal + 2 * ((μ K₁).toReal * (μ K₂).toReal) ≤ D := by
      have hne : (μ.prod μ) B + μ K₁ * μ K₂ + μ K₂ * μ K₁ ≠ ⊤ := by
        refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ?_⟩, ?_⟩ <;>
          exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
      have htr := ENNReal.toReal_mono (measure_ne_top _ _) hsum_le
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)⟩)
          (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
        ENNReal.toReal_add (measure_ne_top _ _)
          (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul] at htr
      change ((μ.prod μ) B).toReal + (μ K₁).toReal * (μ K₂).toReal + (μ K₂).toReal * (μ K₁).toReal ≤ D at htr
      linarith
    have hbound : (μ S).toReal / 3 ≥ D / 3 := by linarith
    have hprod_ge : (D / 3) * (D / 3) ≤ (μ K₁).toReal * (μ K₂).toReal :=
      mul_le_mul (hbound.trans hμK₁) (hbound.trans hμK₂) (by positivity) ENNReal.toReal_nonneg
    have hB_real : ((μ.prod μ) B).toReal ≤ D - (2 / 9) * D ^ 2 := by nlinarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.prod μ) B)]
    exact ENNReal.ofReal_le_ofReal hB_real
  have hlint_le : ∫⁻ t : ℝ, (μ.prod μ) {q : X × X | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} ∂ν ≤
      ENNReal.ofReal (D - (2 / 9) * D ^ 2) := by
    rw [htonelli]; exact hB_le
  have ht_meas : Measurable (fun t : ℝ => (μ.prod μ) {q : X × X | h q.1 + t * φ q.1 = h q.2 + t * φ q.2}) :=
    measurable_measure_prodMk_left hE_meas
  have hex_t : ∃ t ∈ Icc (0 : ℝ) 1,
      (μ.prod μ) {q : X × X | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} ≤
        ENNReal.ofReal (D - (2 / 9) * D ^ 2) := by
    by_contra hall
    push Not at hall
    set c := ENNReal.ofReal (D - (2 / 9) * D ^ 2) with hc_def
    have hgt : c < ∫⁻ t : ℝ, (μ.prod μ) {q : X × X | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} ∂ν := by
      have hae : ∀ᵐ t ∂ν, c < (μ.prod μ) {q : X × X | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} :=
        (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hall)
      have hc_eq : c = ∫⁻ _ : ℝ, c ∂ν := by simp [hν_univ]
      rw [hc_eq]
      have hdiff_pos : 0 < ∫⁻ t : ℝ,
          ((μ.prod μ) {q : X × X | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} - c) ∂ν := by
        let g : ℝ → ℝ≥0∞ := fun t => (μ.prod μ) {q : X × X | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} - c
        have hg_meas : Measurable g := ht_meas.sub measurable_const
        change 0 < ∫⁻ t : ℝ, g t ∂ν
        rw [MeasureTheory.lintegral_pos_iff_support hg_meas]
        have hsupp : Icc (0 : ℝ) 1 ⊆ Function.support g := by
          intro t ht
          exact (tsub_pos_of_lt (hall t ht)).ne'
        calc (0 : ℝ≥0∞) < ν (Icc (0 : ℝ) 1) := by simp [ν, Real.volume_Icc]
          _ ≤ ν (Function.support g) := measure_mono hsupp
      have hadd : ∫⁻ t : ℝ, c ∂ν +
          ∫⁻ t : ℝ, ((μ.prod μ) {q : X × X | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} - c) ∂ν =
          ∫⁻ t : ℝ, (μ.prod μ) {q : X × X | h q.1 + t * φ q.1 = h q.2 + t * φ q.2} ∂ν := by
        rw [← lintegral_add_left measurable_const]
        refine lintegral_congr_ae (hae.mono fun t ht => ?_)
        exact add_tsub_cancel_of_le ht.le
      rw [← hadd]
      have hc_ne_top : ∫⁻ _ : ℝ, c ∂ν ≠ ⊤ := by simp [hν_univ, hc_def]
      exact ENNReal.lt_add_right hc_ne_top hdiff_pos.ne'
    exact (not_le_of_gt hgt) hlint_le
  obtain ⟨t, ht_mem, ht_le⟩ := hex_t
  refine ⟨fun x => h x + t * φ x, hh_cont.add (continuous_const.mul hφ_cont), ?_, ?_, ?_, ?_⟩
  · simp [hh_p, hφ_p]
  · intro x
    linarith [hh_ge x, mul_nonneg ht_mem.1 (hφ_nonneg x)]
  · intro x
    rw [show h x + t * φ x - h x = t * φ x by ring,
      abs_of_nonneg (mul_nonneg ht_mem.1 (hφ_nonneg x))]
    calc t * φ x ≤ 1 * ε := mul_le_mul ht_mem.2 (hφ_le x) (hφ_nonneg x) zero_le_one
      _ = ε := one_mul ε
  · rw [mo368608_diag]
    have hnn : 0 ≤ D - (2 / 9) * D ^ 2 := by
      have hD_le1 : D ≤ 1 := by
        calc D ≤ ((μ.prod μ) univ).toReal :=
              ENNReal.toReal_mono (measure_ne_top (μ.prod μ) univ) (measure_mono (subset_univ _))
          _ = 1 := by simp
      nlinarith
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht_le).trans (by rw [ENNReal.toReal_ofReal hnn])

private lemma mo368608_diag_drop_to {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hno : ∀ x, μ {x} = 0) (p : X) (h₀ : X → ℝ)
    (hh₀_cont : Continuous h₀) (hh₀_p : h₀ p = 0) (hh₀_ge : ∀ x, dist x p ≤ h₀ x)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∃ h' : X → ℝ, Continuous h' ∧ h' p = 0 ∧ (∀ x, dist x p ≤ h' x) ∧
      (∀ x, |h' x - h₀ x| ≤ τ) ∧ mo368608_diag μ h' < η := by
  let P (k : ℕ) :=
    {h : X → ℝ // Continuous h ∧ h p = 0 ∧ (∀ x, dist x p ≤ h x) ∧
      (∀ x, |h x - h₀ x| ≤ τ * (1 - (1 / 2 : ℝ) ^ k))}
  have hstep : ∀ (k : ℕ) (hk : P k), ∃ hk' : P (k + 1),
      mo368608_diag μ hk'.1 ≤ mo368608_diag μ hk.1 - (2 / 9) * (mo368608_diag μ hk.1) ^ 2 := by
    intro k ⟨h, hc, hp, hge, hbd⟩
    obtain ⟨h', hc', hp', hge', hdiff, hdrop⟩ :=
      mo368608_diag_step μ hno p h hc hp hge (ε := τ * (1 / 2 : ℝ) ^ (k + 1)) (by positivity)
    refine ⟨⟨h', hc', hp', hge', fun x => ?_⟩, hdrop⟩
    calc |h' x - h₀ x| = |(h' x - h x) + (h x - h₀ x)| := by ring_nf
      _ ≤ |h' x - h x| + |h x - h₀ x| := abs_add_le _ _
      _ ≤ τ * (1 / 2 : ℝ) ^ (k + 1) + τ * (1 - (1 / 2 : ℝ) ^ k) := add_le_add (hdiff x) (hbd x)
      _ = τ * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by ring
  let seq : ∀ k : ℕ, P k := Nat.rec
    ⟨h₀, hh₀_cont, hh₀_p, hh₀_ge, fun x => by simp⟩
    (fun k hk => (hstep k hk).choose)
  have hdrop : ∀ k : ℕ,
      mo368608_diag μ (seq (k + 1)).1 ≤
        mo368608_diag μ (seq k).1 - (2 / 9) * (mo368608_diag μ (seq k).1) ^ 2 :=
    fun k => (hstep k (seq k)).choose_spec
  by_contra hall
  push Not at hall
  have hge_η : ∀ k : ℕ, η ≤ mo368608_diag μ (seq k).1 := by
    intro k
    have ⟨hc, hp, hge, hbd⟩ := (seq k).2
    refine hall (seq k).1 hc hp hge fun x => ?_
    calc |((seq k).1 x) - h₀ x| ≤ τ * (1 - (1 / 2 : ℝ) ^ k) := hbd x
      _ ≤ τ * 1 := mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]) hτ.le
      _ = τ := mul_one τ
  have hdec : ∀ k : ℕ, mo368608_diag μ (seq (k + 1)).1 ≤ mo368608_diag μ (seq k).1 - (2 / 9) * η ^ 2 := by
    intro k
    have hk := hge_η k
    nlinarith [hdrop k]
  have htel : ∀ k : ℕ, mo368608_diag μ (seq k).1 ≤ mo368608_diag μ (seq 0).1 - k * ((2 / 9) * η ^ 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      linarith [hdec k]
  obtain ⟨k, hk⟩ := exists_nat_gt (mo368608_diag μ (seq 0).1 / ((2 / 9) * η ^ 2))
  have h1 : mo368608_diag μ (seq 0).1 < k * ((2 / 9) * η ^ 2) :=
    (div_lt_iff₀ (by positivity)).mp hk
  linarith [hge_η k, htel k]

private lemma mo368608_exists_delta {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (h : X → ℝ) (hh : Continuous h) {η : ℝ} (hlt : mo368608_diag μ h < η) {δmax : ℝ} (hδmax : 0 < δmax) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δmax ∧ (μ.prod μ) {q : X × X | |h q.1 - h q.2| ≤ δ} < ENNReal.ofReal η := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hltE : (μ.prod μ) {q : X × X | h q.1 = h q.2} < ENNReal.ofReal η :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hlt
  let S : ℕ → Set (X × X) := fun k => {q | |h q.1 - h q.2| ≤ δmax / ((k : ℝ) + 1)}
  have hS_closed : ∀ k, IsClosed (S k) := fun k =>
    isClosed_le ((hh.comp continuous_fst).sub (hh.comp continuous_snd) |>.abs) continuous_const
  have hS_anti : Antitone S := fun i j hij q hq => by
    exact hq.trans (div_le_div_of_nonneg_left hδmax.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1))
  have hS_inter : (⋂ k : ℕ, S k) = {q : X × X | h q.1 = h q.2} := by
    ext q
    simp only [mem_iInter, S, mem_ofPred_eq]
    constructor
    · intro hk
      by_contra hne
      have hpos : 0 < |h q.1 - h q.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨k, hk'⟩ := exists_nat_gt (δmax / |h q.1 - h q.2|)
      have h1 : δmax < |h q.1 - h q.2| * ((k : ℝ) + 1) := by
        have := (div_lt_iff₀ hpos).mp hk'
        nlinarith
      have h2 : δmax / ((k : ℝ) + 1) < |h q.1 - h q.2| :=
        (div_lt_iff₀ (by positivity)).mpr h1
      linarith [hk k]
    · intro heq k; rw [heq, sub_self, abs_zero]; positivity
  have htend : Tendsto (fun k : ℕ => (μ.prod μ) (S k)) atTop
      (𝓝 ((μ.prod μ) {q : X × X | h q.1 = h q.2})) := by
    rw [← hS_inter]
    exact tendsto_measure_iInter_atTop (fun k => (hS_closed k).nullMeasurableSet) hS_anti
      ⟨0, measure_ne_top _ _⟩
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 _ hltE).exists
  refine ⟨δmax / ((k : ℝ) + 1), by positivity, ?_, hk⟩
  exact div_le_self hδmax.le (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma mo368608_exists_null_level_dist {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hno : ∀ x, μ {x} = 0) (p : X) :
    ∃ h : X → ℝ, Continuous h ∧ h p = 0 ∧ (∀ x, dist x p ≤ h x) ∧
      ∀ r : ℝ, μ {x : X | h x = r} = 0 := by
  let State (n : ℕ) :=
    {hd : (X → ℝ) × ℝ //
      Continuous hd.1 ∧ hd.1 p = 0 ∧ (∀ x, dist x p ≤ hd.1 x) ∧
      0 < hd.2 ∧ hd.2 ≤ (1 / 2 : ℝ) ^ n ∧
      (μ.prod μ) {q : X × X | |hd.1 q.1 - hd.1 q.2| ≤ hd.2} < ENNReal.ofReal (1 / ((n : ℝ) + 1))}
  have hbase : State 0 := by
    have h0 := mo368608_diag_drop_to μ hno p (fun x => dist x p)
      (continuous_id.dist continuous_const) (dist_self p) (fun _ => le_rfl)
      (η := 1) (τ := 1) one_pos one_pos
    let h₀ := h0.choose
    have ⟨hc₀, hp₀, hge₀, _, hD₀⟩ := h0.choose_spec
    have hd0 := mo368608_exists_delta μ h₀ hc₀ hD₀ one_pos
    let δ₀ := hd0.choose
    have ⟨hδ₀_pos, hδ₀_le, hδ₀_lt⟩ := hd0.choose_spec
    exact ⟨⟨h₀, δ₀⟩, hc₀, hp₀, hge₀, hδ₀_pos,
      by simpa [δ₀] using hδ₀_le, by simpa [δ₀] using hδ₀_lt⟩
  have hstep : ∀ (n : ℕ) (s : State n),
      ∃ s' : State (n + 1), s'.1.2 ≤ s.1.2 / 2 ∧ ∀ x, |s'.1.1 x - s.1.1 x| ≤ s.1.2 / 4 := by
    intro n ⟨⟨h, δ⟩, hc, hp, hge, hδ_pos, hδ_le, _⟩
    have ⟨h', hc', hp', hge', hdiff, hD'⟩ := mo368608_diag_drop_to μ hno p h hc hp hge
      (η := 1 / ((n : ℝ) + 2)) (τ := δ / 4) (by positivity) (by positivity)
    have ⟨δ', hδ'_pos, hδ'_le, hδ'_lt⟩ := mo368608_exists_delta μ h' hc' hD' (δmax := δ / 2) (by positivity)
    refine ⟨⟨⟨h', δ'⟩, hc', hp', hge', hδ'_pos, ?_, ?_⟩, hδ'_le, hdiff⟩
    · calc δ' ≤ δ / 2 := hδ'_le
        _ ≤ (1 / 2 : ℝ) ^ n / 2 := by linarith
        _ = (1 / 2 : ℝ) ^ (n + 1) := by ring
    · convert hδ'_lt using 2; push_cast; ring
  let seq : ∀ n : ℕ, State n := Nat.rec hbase (fun n s => (hstep n s).choose)
  let hseq : ℕ → X → ℝ := fun n => (seq n).1.1
  let δseq : ℕ → ℝ := fun n => (seq n).1.2
  have hδ_half : ∀ n, δseq (n + 1) ≤ δseq n / 2 := fun n => (hstep n (seq n)).choose_spec.1
  have hstep_bd : ∀ n x, |hseq (n + 1) x - hseq n x| ≤ δseq n / 4 :=
    fun n x => (hstep n (seq n)).choose_spec.2 x
  have hδ_pow : ∀ n k, δseq (n + k) ≤ δseq n * (1 / 2 : ℝ) ^ k := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      calc δseq (n + (k + 1)) = δseq ((n + k) + 1) := by ring_nf
        _ ≤ δseq (n + k) / 2 := hδ_half (n + k)
        _ ≤ δseq n * (1 / 2 : ℝ) ^ k / 2 := by linarith
        _ = δseq n * (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hdiff_pow : ∀ n k x, |hseq (n + k) x - hseq n x| ≤ δseq n / 2 * (1 - (1 / 2 : ℝ) ^ k) := by
    intro n k x
    induction k with
    | zero => simp
    | succ k ih =>
      calc |hseq (n + (k + 1)) x - hseq n x|
          = |(hseq ((n + k) + 1) x - hseq (n + k) x) + (hseq (n + k) x - hseq n x)| := by ring_nf
        _ ≤ |hseq ((n + k) + 1) x - hseq (n + k) x| + |hseq (n + k) x - hseq n x| := abs_add_le _ _
        _ ≤ δseq (n + k) / 4 + δseq n / 2 * (1 - (1 / 2 : ℝ) ^ k) := add_le_add (hstep_bd _ x) ih
        _ ≤ δseq n * (1 / 2 : ℝ) ^ k / 4 + δseq n / 2 * (1 - (1 / 2 : ℝ) ^ k) := by
            linarith [hδ_pow n k]
        _ = δseq n / 2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by ring
  have hdiff_bd : ∀ n m, n ≤ m → ∀ x, |hseq m x - hseq n x| ≤ δseq n / 2 := by
    intro n m hnm x
    have hm : m = n + (m - n) := by omega
    have hδpos : 0 < δseq n := (seq n).2.2.2.2.1
    rw [hm]
    calc |hseq (n + (m - n)) x - hseq n x|
        ≤ δseq n / 2 * (1 - (1 / 2 : ℝ) ^ (m - n)) := hdiff_pow n (m - n) x
      _ ≤ δseq n / 2 * 1 := mul_le_mul_of_nonneg_left
          (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m - n) by positivity])
          (by linarith)
      _ = δseq n / 2 := mul_one _
  have hdiff_exp : ∀ n m, n ≤ m → ∀ x, |hseq m x - hseq n x| ≤ (1 / 2 : ℝ) ^ n := by
    intro n m hnm x
    have hδle : δseq n ≤ (1 / 2 : ℝ) ^ n := (seq n).2.2.2.2.2.1
    calc |hseq m x - hseq n x| ≤ δseq n / 2 := hdiff_bd n m hnm x
      _ ≤ (1 / 2 : ℝ) ^ n / 2 := by linarith
      _ ≤ (1 / 2 : ℝ) ^ n := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
  have hcauchy : ∀ x : X, CauchySeq (fun n => hseq n x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    wlog hle : n ≤ m generalizing m n
    · rw [abs_sub_comm]; exact this n hn m hm (le_of_not_ge hle)
    calc |hseq m x - hseq n x| ≤ (1 / 2 : ℝ) ^ n := hdiff_exp n m hle x
      _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ < ε := hN
  let h : X → ℝ := fun x => limUnder atTop (fun n => hseq n x)
  have htend_pt : ∀ x : X, Tendsto (fun n => hseq n x) atTop (𝓝 (h x)) :=
    fun x => (cauchySeq_tendsto_of_complete (hcauchy x)).choose_spec |> fun hx => by
      simpa [h, hx.limUnder_eq] using hx
  have hlim_bd : ∀ n x, |h x - hseq n x| ≤ δseq n / 2 := by
    intro n x
    have ht : Tendsto (fun m => |hseq m x - hseq n x|) atTop (𝓝 |h x - hseq n x|) :=
      ((htend_pt x).sub_const _).abs
    exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨n, fun m hm => hdiff_bd n m hm x⟩)
  have hlim_exp : ∀ n x, |h x - hseq n x| ≤ (1 / 2 : ℝ) ^ n := by
    intro n x
    have hδle : δseq n ≤ (1 / 2 : ℝ) ^ n := (seq n).2.2.2.2.2.1
    calc |h x - hseq n x| ≤ δseq n / 2 := hlim_bd n x
      _ ≤ (1 / 2 : ℝ) ^ n / 2 := by linarith
      _ ≤ (1 / 2 : ℝ) ^ n := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
  have hunif : TendstoUniformly hseq h atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
    rw [Real.dist_eq]
    calc |h x - hseq n x| ≤ (1 / 2 : ℝ) ^ n := hlim_exp n x
      _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ < ε := hN
  have hh_cont : Continuous h := hunif.continuous (Filter.Eventually.of_forall fun n => (seq n).2.1).frequently
  have hh_p : h p = 0 := by
    have : Tendsto (fun n => hseq n p) atTop (𝓝 0) := by
      simp_rw [show ∀ n, hseq n p = 0 from fun n => (seq n).2.2.1]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (htend_pt p) this
  have hh_ge : ∀ x, dist x p ≤ h x := fun x =>
    ge_of_tendsto (htend_pt x) (Filter.Eventually.of_forall fun n => (seq n).2.2.2.1 x |> fun h => h)
  have hdiag0 : (μ.prod μ) {q : X × X | h q.1 = h q.2} = 0 := by
    have hle : ∀ n : ℕ, (μ.prod μ) {q : X × X | h q.1 = h q.2} ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      intro n
      have hsub : {q : X × X | h q.1 = h q.2} ⊆ {q : X × X | |hseq n q.1 - hseq n q.2| ≤ δseq n} := by
        intro q hq
        simp only [mem_ofPred_eq] at hq ⊢
        calc |hseq n q.1 - hseq n q.2|
            = |(hseq n q.1 - h q.1) + (h q.2 - hseq n q.2)| := by rw [hq]; ring_nf
          _ ≤ |hseq n q.1 - h q.1| + |h q.2 - hseq n q.2| := abs_add_le _ _
          _ = |h q.1 - hseq n q.1| + |h q.2 - hseq n q.2| := by rw [abs_sub_comm (hseq n q.1)]
          _ ≤ δseq n / 2 + δseq n / 2 := add_le_add (hlim_bd n q.1) (hlim_bd n q.2)
          _ = δseq n := by ring
      exact (measure_mono hsub).trans (seq n).2.2.2.2.2.2.le
    refine le_antisymm ?_ (bot_le)
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hle)
  have hnull_lvl : ∀ r : ℝ, μ {x : X | h x = r} = 0 := by
    intro r
    have hsub : {x : X | h x = r} ×ˢ {x : X | h x = r} ⊆ {q : X × X | h q.1 = h q.2} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩; exact hx.trans hy.symm
    have hsq : μ {x : X | h x = r} * μ {x : X | h x = r} = 0 := by
      rw [← Measure.prod_prod]
      exact le_antisymm ((measure_mono hsub).trans hdiag0.le) bot_le
    exact mul_self_eq_zero.mp hsq
  exact ⟨h, hh_cont, hh_p, hh_ge, hnull_lvl⟩

theorem OMA.solution : type_of% @OMA.S_mo_368608.main := by
  intro X instM instC instNE instMS instBS T hT_cont hT_dens μ hμ_prob hT_mp _
  classical
  let p : X := Classical.arbitrary X
  by_cases hfin : Finite X
  · have hopen_disc : ∀ s : Set X, IsOpen s := fun s =>
      (isClosed_compl_iff.mp (Set.toFinite sᶜ).isClosed)
    let d : MetricSpace X :=
      MetricSpace.ofDistTopology (fun x y => if x = y then (0 : ℝ) else 1)
        (fun x => by simp)
        (fun x y => by by_cases h : x = y <;> simp [h, eq_comm])
        (fun x y z => by
          by_cases h1 : x = y <;> by_cases h2 : y = z <;> by_cases h3 : x = z <;>
            simp_all)
        (fun s => ⟨fun _ x hx => ⟨1, one_pos, fun y hy => by
            by_cases hxy : x = y
            · subst hxy; exact hx
            · simp [hxy] at hy⟩,
          fun _ => hopen_disc s⟩)
        (fun x y h => by by_contra hne; simp [hne] at h)
    refine ⟨p, d, rfl, fun r hr => ?_⟩
    have hfr : frontier (@Metric.ball X d.toPseudoMetricSpace p r) = ∅ := by
      have ho : IsOpen (@Metric.ball X d.toPseudoMetricSpace p r) := hopen_disc _
      have hc : IsClosed (@Metric.ball X d.toPseudoMetricSpace p r) :=
        (Set.toFinite _).isClosed
      rw [frontier_eq_closure_inter_closure, hc.closure_eq,
        (isClosed_compl_iff.mpr ho).closure_eq, inter_compl_self]
    rw [hfr, measure_empty]
  · have : Infinite X := not_finite_iff_infinite.mp hfin
    have hno : ∀ x : X, μ {x} = 0 := mo368608_no_atoms T hT_dens μ hT_mp
    obtain ⟨h, hh_cont, hh_p, hh_ge, hnull_lvl⟩ := mo368608_exists_null_level_dist μ hno p
    let dFun : X → X → ℝ := fun x y => max (dist x y) |h x - h y|
    have hd_top : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, dFun x y < ε → y ∈ s := by
      intro s
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        exact ⟨ε, hε, fun y hy => hball (Metric.mem_ball.mpr (by
          rw [dist_comm]; exact (le_max_left _ _).trans_lt hy))⟩
      · intro hs x hx
        obtain ⟨ε, hε, hsub⟩ := hs x hx
        obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hh_cont.continuousAt ε hε
        refine ⟨min ε δ, lt_min hε hδ, fun y hy => hsub y ?_⟩
        rw [Metric.mem_ball, dist_comm] at hy
        refine max_lt (hy.trans_le (min_le_left _ _)) ?_
        have := hcont (by rw [dist_comm]; exact hy.trans_le (min_le_right _ _))
        rwa [Real.dist_eq, abs_sub_comm] at this
    have hd_tri : ∀ x y z : X, dFun x z ≤ dFun x y + dFun y z := by
      intro x y z
      have habs : |h x - h z| ≤ |h x - h y| + |h y - h z| := by
        calc |h x - h z| = |(h x - h y) + (h y - h z)| := by ring_nf
          _ ≤ |h x - h y| + |h y - h z| := abs_add_le _ _
      exact max_le
        ((dist_triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        (habs.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    let d : MetricSpace X :=
      MetricSpace.ofDistTopology dFun
        (fun x => by simp [dFun])
        (fun x y => by simp [dFun, dist_comm, abs_sub_comm])
        hd_tri
        hd_top
        (fun x y hxy => dist_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hxy.le) dist_nonneg))
    refine ⟨p, d, rfl, fun r hr => ?_⟩
    have hfr_sub : frontier (@Metric.ball X d.toPseudoMetricSpace p r) ⊆ {x : X | h x = r} := by
      intro x hx
      have hcl : x ∈ @Metric.closedBall X d.toPseudoMetricSpace p r :=
        (@Metric.isClosed_closedBall X d.toPseudoMetricSpace p r).closure_subset_iff.mpr
          (@Metric.ball_subset_closedBall X d.toPseudoMetricSpace p r) hx.1
      have hnot : x ∉ @Metric.ball X d.toPseudoMetricSpace p r := fun hmem =>
        hx.2 ((@Metric.isOpen_ball X d.toPseudoMetricSpace p r).interior_eq.symm ▸ hmem)
      have hdeq : dFun x p = r := le_antisymm hcl (le_of_not_gt hnot)
      have hdxp : dFun x p = h x := by
        have hnn : 0 ≤ h x := (@dist_nonneg X instM.toPseudoMetricSpace x p).trans (hh_ge x)
        simp only [dFun, hh_p, sub_zero, abs_of_nonneg hnn]
        exact max_eq_right (hh_ge x)
      exact hdxp.symm.trans hdeq
    exact le_antisymm ((measure_mono hfr_sub).trans (hnull_lvl r).le) bot_le
