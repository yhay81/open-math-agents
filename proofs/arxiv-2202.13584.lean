import OMAStatements.S_arxiv_2202_13584

namespace OMA.S_arxiv_2202_13584_Proof

open OMA.S_arxiv_2202_13584 MeasureTheory Filter Topology
open scoped ENNReal NNReal

private lemma lintegral_comp_smul_ST {n : ℕ} {c : ℝ} (hc : 0 < c)
    (f : OMA.S_arxiv_2202_13584.ST n → ℝ≥0∞) :
    ∫⁻ z, f (c • z) = ENNReal.ofReal ((c ^ (n + 1))⁻¹) * ∫⁻ z, f z := by
  have h1 : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      ∫⁻ x, g (c • x) = ENNReal.ofReal ((c ^ n)⁻¹) * ∫⁻ x, g x := by
    intro g
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have hmap : Measure.map (fun x : EuclideanSpace ℝ (Fin n) => c • x) volume =
        ENNReal.ofReal ((c ^ n)⁻¹) • volume := by
      have hsm := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hc.ne'
      rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos hc _))] at hsm
      exact hsm
    let hme : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
      (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
    calc ∫⁻ x, g (c • x) = ∫⁻ x, g (hme x) := rfl
      _ = ∫⁻ x, g x ∂(Measure.map hme volume) := by rw [← lintegral_map_equiv g hme]
      _ = ∫⁻ x, g x ∂(ENNReal.ofReal ((c ^ n)⁻¹) • volume) := by rw [show (⇑hme : _ → _) = (c • ·) from rfl, hmap]
      _ = ENNReal.ofReal ((c ^ n)⁻¹) * ∫⁻ x, g x := by rw [lintegral_smul_measure, smul_eq_mul]
  have h2 : ∀ g : ℝ → ℝ≥0∞, ∫⁻ t, g (c * t) = ENNReal.ofReal c⁻¹ * ∫⁻ t, g t := by
    intro g
    have hmap : Measure.map (fun t : ℝ => c • t) (volume : Measure ℝ) =
        ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
      have hsm := Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
      simp [abs_of_pos (inv_pos.mpr hc)] at hsm
      exact hsm
    let hme : ℝ ≃ᵐ ℝ := (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
    calc ∫⁻ t, g (c * t) = ∫⁻ t, g (hme t) := rfl
      _ = ∫⁻ t, g t ∂(Measure.map hme volume) := by rw [← lintegral_map_equiv g hme]
      _ = ∫⁻ t, g t ∂(ENNReal.ofReal c⁻¹ • volume) := by rw [show (⇑hme : _ → _) = (c • ·) from rfl, hmap]
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ t, g t := by rw [lintegral_smul_measure, smul_eq_mul]
  rw [Measure.volume_eq_prod]
  let hme_all : OMA.S_arxiv_2202_13584.ST n ≃ᵐ OMA.S_arxiv_2202_13584.ST n :=
    (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  have hprod_map : Measure.map (fun z : OMA.S_arxiv_2202_13584.ST n => c • z)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ)) =
      ENNReal.ofReal ((c ^ (n + 1))⁻¹) •
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ)) := by
    have h1m : Measure.map (fun x : EuclideanSpace ℝ (Fin n) => c • x) volume =
        ENNReal.ofReal ((c ^ n)⁻¹) • volume := by
      have hsm := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hc.ne'
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hc _))] at hsm
      exact hsm
    have h2m : Measure.map (fun t : ℝ => c • t) (volume : Measure ℝ) =
        ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
      have hsm := Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
      simp [abs_of_pos (inv_pos.mpr hc)] at hsm
      exact hsm
    have hsm_prod : (fun z : OMA.S_arxiv_2202_13584.ST n => c • z) =
        Prod.map (fun x : EuclideanSpace ℝ (Fin n) => c • x) (fun t : ℝ => c • t) := rfl
    rw [hsm_prod, ← Measure.map_prod_map (volume : Measure (EuclideanSpace ℝ (Fin n))) (volume : Measure ℝ)
      (measurable_const_smul c) (measurable_const_smul c), h1m, h2m,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (by positivity), ← mul_inv, ← pow_succ]
  calc ∫⁻ z, f (c • z) ∂(volume.prod volume)
      = ∫⁻ z, f (hme_all z) ∂(volume.prod volume) := rfl
    _ = ∫⁻ z, f z ∂(Measure.map hme_all (volume.prod volume)) := by
        rw [← lintegral_map_equiv f hme_all]
    _ = ∫⁻ z, f z ∂(ENNReal.ofReal ((c ^ (n + 1))⁻¹) • (volume.prod volume)) := by
        rw [show (⇑hme_all : _ → _) = (c • ·) from rfl, hprod_map]
    _ = ENNReal.ofReal ((c ^ (n + 1))⁻¹) * ∫⁻ z, f z ∂(volume.prod volume) := by
        rw [lintegral_smul_measure, smul_eq_mul]

-- Helper: volume of EuclideanSpace box ∏ [lo i, hi i]
private lemma volume_eucl_box {n : ℕ} (lo hi : Fin n → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (lo i) (hi i)} =
      ∏ i : Fin n, ENNReal.ofReal (hi i - lo i) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  have hset : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (lo i) (hi i)} =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Set.Icc lo hi := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩⟩
  rw [hset, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]

-- Helper: volume of EuclideanSpace box [0, δ]^n
private lemma volume_box {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    volume {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc 0 δ} =
      ENNReal.ofReal (δ ^ n) := by
  rw [volume_eucl_box (fun _ => 0) (fun _ => δ)]
  simp [ENNReal.ofReal_pow hδ]

-- Helper: box B_δ in ST n
private def Bset (n : ℕ) (δ : ℝ) : Set (OMA.S_arxiv_2202_13584.ST n) :=
  {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc 0 δ} ×ˢ Set.Icc 0 δ

private lemma measurableSet_Bset (n : ℕ) (δ : ℝ) : MeasurableSet (Bset n δ) := by
  refine MeasurableSet.prod ?_ measurableSet_Icc
  have : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc 0 δ} =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) => x i) ⁻¹' Set.Icc 0 δ := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma volume_Bset (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (Bset n δ) = ENNReal.ofReal (δ ^ (n + 1)) := by
  rw [Bset, Measure.volume_eq_prod, Measure.prod_prod, volume_box hδ, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul (pow_nonneg hδ n), pow_succ]

-- Helper: base box X_0 in ℝ^n with x_0 ∈ [1, 2], x_i ∈ [0, 1] for i ≠ 0
private def X0 (n : ℕ) (hn : 1 ≤ n) : Set (EuclideanSpace ℝ (Fin n)) :=
  let i0 : Fin n := ⟨0, by omega⟩
  {x : EuclideanSpace ℝ (Fin n) | x i0 ∈ Set.Icc 1 2 ∧ ∀ i : Fin n, i ≠ i0 → x i ∈ Set.Icc 0 1}

private lemma measurableSet_X0 (n : ℕ) (hn : 1 ≤ n) : MeasurableSet (X0 n hn) := by
  let i0 : Fin n := ⟨0, by omega⟩
  have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x i0 ∈ Set.Icc (1 : ℝ) 2} :=
    measurableSet_Icc.preimage (EuclideanSpace.proj i0).continuous.measurable
  have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, i ≠ i0 → x i ∈ Set.Icc (0 : ℝ) 1} := by
    have : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, i ≠ i0 → x i ∈ Set.Icc (0 : ℝ) 1} =
        ⋂ i : Fin n, ⋂ (_ : i ≠ i0), (fun x : EuclideanSpace ℝ (Fin n) => x i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable
  exact h1.inter h2

private lemma volume_X0 (n : ℕ) (hn : 1 ≤ n) : volume (X0 n hn) = 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let lo : Fin n → ℝ := fun i => if i = i0 then 1 else 0
  let hi : Fin n → ℝ := fun i => if i = i0 then 2 else 1
  have hset : X0 n hn = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (lo i) (hi i)} := by
    ext x
    simp only [X0, Set.mem_ofPred_eq, lo, hi]
    constructor
    · rintro ⟨h0, hother⟩ i
      by_cases hi0 : i = i0
      · subst hi0; simpa using h0
      · simpa [hi0] using hother i hi0
    · intro hall
      refine ⟨?_, fun i hi0 => ?_⟩
      · have h := hall i0
        change lo i0 ≤ x i0 ∧ x i0 ≤ hi i0 at h
        simpa [lo, hi] using h
      · have h := hall i
        change lo i ≤ x i ∧ x i ≤ hi i at h
        by_cases h' : i = i0
        · exact absurd h' hi0
        · simpa [lo, hi, h'] using h
  rw [hset, volume_eucl_box lo hi]
  have : ∀ i : Fin n, hi i - lo i = 1 := fun i => by
    by_cases h : i = i0
    · simp [lo, hi, h]; norm_num
    · simp [lo, hi, h]
  simp [this]

-- Helper: shifted thin cone shell S_δ of volume δ, strictly outside light cone relative to B_δ
private def Sset (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) : Set (ST n) :=
  {z : ST n | z.1 ∈ X0 n hn ∧ z.2 ∈ Set.Icc (‖z.1‖ + (n + 2 : ℝ) * δ) (‖z.1‖ + (n + 3 : ℝ) * δ)}

private lemma measurableSet_Sset (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) : MeasurableSet (Sset n hn δ) := by
  have h1 : MeasurableSet {z : ST n | z.1 ∈ X0 n hn} := (measurableSet_X0 n hn).preimage measurable_fst
  have h2 : MeasurableSet {z : ST n | ‖z.1‖ + (n + 2 : ℝ) * δ ≤ z.2} :=
    measurableSet_le (continuous_norm.comp continuous_fst |>.add continuous_const).measurable measurable_snd
  have h3 : MeasurableSet {z : ST n | z.2 ≤ ‖z.1‖ + (n + 3 : ℝ) * δ} :=
    measurableSet_le measurable_snd (continuous_norm.comp continuous_fst |>.add continuous_const).measurable
  exact h1.inter (h2.inter h3)

private lemma volume_Sset (n : ℕ) (hn : 1 ≤ n) {δ : ℝ} (_hδ : 0 ≤ δ) :
    volume (Sset n hn δ) = ENNReal.ofReal δ := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_Sset n hn δ)]
  have hslice : ∀ x : EuclideanSpace ℝ (Fin n),
      volume (Prod.mk x ⁻¹' Sset n hn δ) =
        (X0 n hn).indicator (fun _ => ENNReal.ofReal δ) x := by
    intro x
    by_cases hx : x ∈ X0 n hn
    · have : Prod.mk x ⁻¹' Sset n hn δ = Set.Icc (‖x‖ + (n + 2 : ℝ) * δ) (‖x‖ + (n + 3 : ℝ) * δ) := by
        ext t; simp [Sset, hx]
      rw [this, Set.indicator_of_mem hx, Real.volume_Icc]
      congr 1; ring
    · have : Prod.mk x ⁻¹' Sset n hn δ = ∅ := by ext t; simp [Sset, hx]
      rw [this, Set.indicator_of_notMem hx, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator (measurableSet_X0 n hn), setLIntegral_const, volume_X0 n hn, mul_one]

-- Helper: lower bound on K a (z - w) for z ∈ Sset n hn δ and w ∈ Bset n δ (0 < δ ≤ 1)
private lemma K_lower_on_S_B {n : ℕ} (hn : 1 ≤ n) {a δ : ℝ} (ha : 0 < a)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {z w : ST n} (hz : z ∈ Sset n hn δ) (hw : w ∈ Bset n δ) :
    ENNReal.ofReal ((10 * ((n + 4 : ℝ) ^ 2) * δ) ^ (-a)) ≤ K a (z - w) := by
  have hX_norm : ‖z.1‖ ≤ n + 3 := by
    have hsq : ‖z.1‖ ^ 2 ≤ (n + 3 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      let i0 : Fin n := ⟨0, by omega⟩
      calc ∑ i : Fin n, ‖z.1 i‖ ^ 2
          = ‖z.1 i0‖ ^ 2 + ∑ i ∈ Finset.univ.erase i0, ‖z.1 i‖ ^ 2 :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)).symm
        _ ≤ 4 + ∑ _i ∈ Finset.univ.erase i0, (1 : ℝ) := by
            have h0 : ‖z.1 i0‖ ^ 2 ≤ 4 := by
              have ⟨hl, hr⟩ := hz.1.1
              rw [Real.norm_eq_abs, sq_abs]; nlinarith
            have hrest : ∑ i ∈ Finset.univ.erase i0, ‖z.1 i‖ ^ 2 ≤
                ∑ _i ∈ Finset.univ.erase i0, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have ⟨hl, hr⟩ := hz.1.2 i (Finset.ne_of_mem_erase hi)
              rw [Real.norm_eq_abs, sq_abs]; nlinarith
            linarith
        _ = 4 + (n - 1 : ℕ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
            simp
        _ = (n + 3 : ℝ) := by
            rw [Nat.cast_sub hn]; push_cast; ring
    have h1 : (n + 3 : ℝ) ≤ (n + 3 : ℝ) ^ 2 := by nlinarith
    nlinarith [norm_nonneg z.1]
  have hw_norm : ‖w.1‖ ≤ n * δ := by
    have hsq : ‖w.1‖ ^ 2 ≤ (n * δ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖w.1 i‖ ^ 2
          ≤ ∑ _i : Fin n, δ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have ⟨hl, hr⟩ := hw.1 i
            rw [Real.norm_eq_abs, sq_abs]; nlinarith
        _ = (n : ℝ) * δ ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ (n * δ) ^ 2 := by
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            nlinarith [sq_nonneg δ]
    have : ‖w.1‖ ^ 2 ≤ ((n : ℝ) * δ) ^ 2 := hsq
    have hnn : 0 ≤ (n : ℝ) * δ := by positivity
    exact le_of_sq_le_sq hsq hnn
  have hz2_lo : ‖z.1‖ + (n + 2 : ℝ) * δ ≤ z.2 := hz.2.1
  have hz2_hi : z.2 ≤ ‖z.1‖ + (n + 3 : ℝ) * δ := hz.2.2
  have hw2_lo : 0 ≤ w.2 := hw.2.1
  have hw2_hi : w.2 ≤ δ := hw.2.2
  have hnorm_sub_hi : ‖z.1 - w.1‖ ≤ ‖z.1‖ + n * δ := (norm_sub_le z.1 w.1).trans (by linarith)
  have hnorm_sub_lo : ‖z.1‖ - n * δ ≤ ‖z.1 - w.1‖ := by
    have := norm_sub_norm_le z.1 w.1; linarith
  have hzw2_lo : ‖z.1‖ + (n + 1 : ℝ) * δ ≤ z.2 - w.2 := by linarith
  have hzw2_hi : z.2 - w.2 ≤ ‖z.1‖ + (n + 3 : ℝ) * δ := by linarith
  have hpos : 0 < (z.2 - w.2) ^ 2 - ‖z.1 - w.1‖ ^ 2 := by
    have h1 : 0 ≤ ‖z.1 - w.1‖ := norm_nonneg _
    nlinarith
  have hhi : (z.2 - w.2) ^ 2 - ‖z.1 - w.1‖ ^ 2 ≤ 10 * ((n + 4 : ℝ) ^ 2) * δ := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (z.2 - w.2) ^ 2 ≤ (‖z.1‖ + (n + 3 : ℝ) * δ) ^ 2 :=
      pow_le_pow_left₀ (by linarith [norm_nonneg z.1]) hzw2_hi 2
    have h2 : ‖z.1‖ ^ 2 - 2 * ‖z.1‖ * (n * δ) ≤ ‖z.1 - w.1‖ ^ 2 := by
      by_cases hnn : 0 ≤ ‖z.1‖ - n * δ
      · have := pow_le_pow_left₀ hnn hnorm_sub_lo 2
        nlinarith [sq_nonneg (n * δ)]
      · have : ‖z.1‖ < n * δ := by linarith
        nlinarith [norm_nonneg z.1, sq_nonneg ‖z.1 - w.1‖]
    have hδ2 : δ ^ 2 ≤ δ := by nlinarith
    nlinarith [norm_nonneg z.1]
  have habs_eq : |‖(z - w).1‖ ^ 2 - (z - w).2 ^ 2| = (z.2 - w.2) ^ 2 - ‖z.1 - w.1‖ ^ 2 := by
    change |‖z.1 - w.1‖ ^ 2 - (z.2 - w.2) ^ 2| = _
    rw [abs_of_neg (by linarith)]; ring
  unfold K
  rw [habs_eq, ENNReal.ofReal_rpow_of_pos hpos]
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow_of_nonpos hpos hhi (by linarith)

-- Helper: lower bound on (∫⁻ (conv a 1_A)^q)^(1/q) when K ≥ c on E × A
private lemma norm_conv_indicator_ge {n : ℕ} {a q : ℝ} (hq : 0 < q)
    {A E : Set (ST n)} (hA : MeasurableSet A) (hE : MeasurableSet E)
    {c : ℝ≥0∞} (hK : ∀ z ∈ E, ∀ w ∈ A, c ≤ K a (z - w)) :
    c * volume A * volume E ^ (1 / q) ≤
      (∫⁻ z, conv a (A.indicator 1) z ^ q) ^ (1 / q) := by
  have hpt : ∀ z ∈ E, c * volume A ≤ conv a (A.indicator 1) z := by
    intro z hz
    calc c * volume A = ∫⁻ w in A, c := by simp
      _ ≤ ∫⁻ w in A, K a (z - w) := setLIntegral_mono' hA fun w hw => hK z hz w hw
      _ = ∫⁻ w, A.indicator 1 w * K a (z - w) := by
          rw [← lintegral_indicator hA]
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ A <;> simp [hw]
      _ = conv a (A.indicator 1) z := rfl
  have hpow : (c * volume A) ^ q * volume E ≤ ∫⁻ z, conv a (A.indicator 1) z ^ q := by
    calc (c * volume A) ^ q * volume E
        = ∫⁻ z in E, (c * volume A) ^ q := by simp
      _ ≤ ∫⁻ z in E, conv a (A.indicator 1) z ^ q :=
          setLIntegral_mono' hE fun z hz => ENNReal.rpow_le_rpow (hpt z hz) hq.le
      _ ≤ ∫⁻ z, conv a (A.indicator 1) z ^ q := setLIntegral_le_lintegral _ _
  have h := ENNReal.rpow_le_rpow hpow (by positivity : 0 ≤ 1 / q)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one] at h
  exact h

-- Helper: exponent comparison from δ^α ≤ D * δ^β for all δ ∈ (0, 1]
private lemma exp_ge_of_le_small {α β D : ℝ} (hD : 0 < D)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ α ≤ D * δ ^ β) : β ≤ α := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < β - α := by linarith
  have hlim : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (β - α)) atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
      have h1 := tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      refine h1.congr fun k => ?_
      simp [Function.comp_def, one_div]
    simpa [Real.zero_rpow hpos.ne'] using h0.rpow_const (Or.inr hpos.le)
  have hev : ∀ᶠ k : ℕ in atTop, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (β - α) < D⁻¹ :=
    hlim.eventually (gt_mem_nhds (inv_pos.mpr hD))
  obtain ⟨k, hk⟩ := hev.exists
  set δ : ℝ := (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℕ) ≤ k + 1 := Nat.succ_pos k
    exact_mod_cast this
  have hineq := h δ hδ0 hδ1
  have hmul : δ ^ α * (D * δ ^ (β - α)) < δ ^ α * 1 := by
    apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos hδ0 α)
    have := mul_lt_mul_of_pos_left hk hD
    rwa [mul_inv_cancel₀ hD.ne'] at this
  rw [mul_one, ← mul_assoc, mul_comm (δ ^ α) D, mul_assoc, ← Real.rpow_add hδ0,
    show α + (β - α) = β by ring] at hmul
  linarith

-- Helper: (∫⁻ (1_A)^p)^(1/p) = (volume A)^(1/p)
private lemma norm_indicator_eq {n : ℕ} {p : ℝ} (hp : 0 < p) {A : Set (ST n)} (hA : MeasurableSet A) :
    (∫⁻ z, (A.indicator 1 z) ^ p) ^ (1 / p) = volume A ^ (1 / p) := by
  congr 1
  have : ∀ z : ST n, (A.indicator (1 : ST n → ℝ≥0∞) z) ^ p = A.indicator (1 : ST n → ℝ≥0∞) z := fun z => by
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, Pi.one_apply, ENNReal.one_rpow]
    · rw [Set.indicator_of_notMem hz, ENNReal.zero_rpow_of_pos hp]
  simp_rw [this]
  simp [lintegral_indicator hA]

end OMA.S_arxiv_2202_13584_Proof

namespace OMA.S_arxiv_2202_13584_Proof

open OMA.S_arxiv_2202_13584 MeasureTheory Filter Topology
open scoped ENNReal NNReal

private lemma K_smul {n : ℕ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (z : ST n) :
    K a (c • z) = ENNReal.ofReal (c ^ (-2 * a)) * K a z := by
  unfold K
  have h1 : |‖(c • z).1‖ ^ 2 - (c • z).2 ^ 2| = c ^ 2 * |‖z.1‖ ^ 2 - z.2 ^ 2| := by
    change |‖c • z.1‖ ^ 2 - (c * z.2) ^ 2| = _
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, mul_pow, ← mul_sub, abs_mul,
      abs_of_pos (pow_pos hc 2)]
  rw [h1]
  by_cases h0 : |‖z.1‖ ^ 2 - z.2 ^ 2| = 0
  · simp only [h0, mul_zero, ENNReal.ofReal_zero]
    rw [ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc _)).ne']
  · have hpos : 0 < |‖z.1‖ ^ 2 - z.2 ^ 2| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hc 2) hpos),
      ENNReal.ofReal_rpow_of_pos hpos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
    congr 1
    rw [Real.mul_rpow (pow_nonneg hc.le 2) hpos.le, ← Real.rpow_natCast c 2,
      ← Real.rpow_mul hc.le, show ((2 : ℕ) : ℝ) * (-a) = -2 * a by push_cast; ring]

private lemma part1 {n : ℕ} (hn : 1 ≤ n) {a p q : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (hq : 0 < q)
    {C : ℝ≥0} (hB : ∀ f : ST n → ℝ≥0∞, Measurable f →
      (∫⁻ z, conv a f z ^ q) ^ (1 / q) ≤ C * (∫⁻ z, f z ^ p) ^ (1 / p)) :
    2 * a = (n + 1) * (1 - 1 / p + 1 / q) := by
  have hp0 : 0 < p := by linarith
  let g : ST n → ℝ≥0∞ := (Bset n 1).indicator 1
  have hg_meas : Measurable g := measurable_const.indicator (measurableSet_Bset n 1)
  have hg_norm : (∫⁻ z, g z ^ p) ^ (1 / p) = 1 := by
    rw [norm_indicator_eq hp0 (measurableSet_Bset n 1), volume_Bset n (by norm_num)]
    simp
  set I0 : ℝ≥0∞ := (∫⁻ z, conv a g z ^ q) ^ (1 / q)
  have hI0_pos : 0 < I0 := by
    have hlow := norm_conv_indicator_ge (a := a) hq (measurableSet_Bset n 1)
      (measurableSet_Sset n hn 1) (c := ENNReal.ofReal ((10 * ((n + 4 : ℝ) ^ 2) * 1) ^ (-a)))
      (fun z hz w hw => K_lower_on_S_B hn ha (by norm_num) le_rfl hz hw)
    rw [volume_Bset n (by norm_num), volume_Sset n hn (by norm_num)] at hlow
    have hpos : 0 < ENNReal.ofReal ((10 * ((n + 4 : ℝ) ^ 2) * 1) ^ (-a)) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
    exact lt_of_lt_of_le (by simpa using hpos) hlow
  have hI0_lt : I0 < ⊤ := by
    have h := hB g hg_meas
    rw [hg_norm, mul_one] at h
    exact lt_of_le_of_lt h ENNReal.coe_lt_top
  have hscale : ∀ c : ℝ, 0 < c →
      ENNReal.ofReal (c ^ ((n + 1 : ℝ) - 2 * a + (n + 1 : ℝ) / q)) * I0 ≤
        C * ENNReal.ofReal (c ^ ((n + 1 : ℝ) / p)) := by
    intro c hc
    let fc : ST n → ℝ≥0∞ := fun z => g (c⁻¹ • z)
    have hfc_meas : Measurable fc := hg_meas.comp (measurable_const_smul c⁻¹)
    have hnorm_fc : (∫⁻ z, fc z ^ p) ^ (1 / p) = ENNReal.ofReal (c ^ ((n + 1 : ℝ) / p)) := by
      have h1 : ∫⁻ z, fc z ^ p = ENNReal.ofReal (c ^ (n + 1)) * ∫⁻ z, g z ^ p := by
        simpa [fc, inv_pow, inv_inv] using
          lintegral_comp_smul_ST (inv_pos.mpr hc) (fun z => g z ^ p)
      have hgp : ∫⁻ z, g z ^ p = 1 := by
        have := congrArg (fun x : ℝ≥0∞ => x ^ p) hg_norm
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.one_rpow] at this
        exact this
      rw [h1, hgp, mul_one, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hc.le _) (by positivity),
        ← Real.rpow_natCast c (n + 1), ← Real.rpow_mul hc.le]
      push_cast; rw [mul_one_div]
    have hconv_fc : ∀ z : ST n, conv a fc (c • z) =
        ENNReal.ofReal (c ^ ((n + 1 : ℝ) - 2 * a)) * conv a g z := by
      intro z
      unfold conv
      have hsub := lintegral_comp_smul_ST hc (fun w => fc w * K a (c • z - w))
      have h2 : ∫⁻ w, fc w * K a (c • z - w) =
          ENNReal.ofReal (c ^ (n + 1)) * ∫⁻ w, fc (c • w) * K a (c • z - c • w) := by
        rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc.le _),
          mul_inv_cancel₀ (pow_pos hc _).ne', ENNReal.ofReal_one, one_mul]
      rw [h2]
      have h3 : ∀ w : ST n, fc (c • w) * K a (c • z - c • w) =
          ENNReal.ofReal (c ^ (-2 * a)) * (g w * K a (z - w)) := by
        intro w
        rw [show fc (c • w) = g w by simp [fc, inv_smul_smul₀ hc.ne'],
          ← smul_sub, K_smul ha hc (z - w)]
        ring
      simp_rw [h3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc.le _), ← Real.rpow_natCast c (n + 1),
        ← Real.rpow_add hc]
      push_cast; ring_nf
    have hnorm_conv : (∫⁻ z, conv a fc z ^ q) ^ (1 / q) =
        ENNReal.ofReal (c ^ ((n + 1 : ℝ) - 2 * a + (n + 1 : ℝ) / q)) * I0 := by
      have hsub := lintegral_comp_smul_ST hc (fun z => conv a fc z ^ q)
      have h2 : ∫⁻ z, conv a fc z ^ q =
          ENNReal.ofReal (c ^ (n + 1)) * ∫⁻ z, conv a fc (c • z) ^ q := by
        rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc.le _),
          mul_inv_cancel₀ (pow_pos hc _).ne', ENNReal.ofReal_one, one_mul]
      rw [h2]
      simp_rw [hconv_fc, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
        ← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hc.le _) (by positivity),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hc.le _) _),
        ← Real.rpow_natCast c (n + 1), ← Real.rpow_mul hc.le, ← Real.rpow_add hc]
      simp only [I0, one_div]
      congr 2; push_cast; ring
    have h := hB fc hfc_meas
    rw [hnorm_conv, hnorm_fc] at h
    exact h
  have hreal : ∀ c : ℝ, 0 < c →
      c ^ ((n + 1 : ℝ) - 2 * a + (n + 1 : ℝ) / q) * I0.toReal ≤
        (C : ℝ) * c ^ ((n + 1 : ℝ) / p) := by
    intro c hc
    have h := hscale c hc
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _)] using hr
  have hI0r : 0 < I0.toReal := ENNReal.toReal_pos hI0_pos.ne' hI0_lt.ne
  have hD : 0 < ((C : ℝ) + 1) / I0.toReal := by positivity
  have hle1 : (n + 1 : ℝ) / p ≤ (n + 1 : ℝ) - 2 * a + (n + 1 : ℝ) / q := by
    refine exp_ge_of_le_small hD fun δ hδ0 _ => ?_
    have h := hreal δ hδ0
    rw [div_mul_eq_mul_div, le_div_iff₀ hI0r]
    calc δ ^ ((n + 1 : ℝ) - 2 * a + (n + 1 : ℝ) / q) * I0.toReal
        ≤ (C : ℝ) * δ ^ ((n + 1 : ℝ) / p) := h
      _ ≤ ((C : ℝ) + 1) * δ ^ ((n + 1 : ℝ) / p) := by gcongr; linarith
  have hle2 : (n + 1 : ℝ) - 2 * a + (n + 1 : ℝ) / q ≤ (n + 1 : ℝ) / p := by
    have h := exp_ge_of_le_small (α := -((n + 1 : ℝ) - 2 * a + (n + 1 : ℝ) / q))
      (β := -((n + 1 : ℝ) / p)) hD fun δ hδ0 _ => by
        have h' := hreal δ⁻¹ (inv_pos.mpr hδ0)
        rw [Real.inv_rpow hδ0.le, Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le,
          ← Real.rpow_neg hδ0.le] at h'
        rw [div_mul_eq_mul_div, le_div_iff₀ hI0r]
        calc δ ^ (-((n + 1 : ℝ) - 2 * a + (n + 1 : ℝ) / q)) * I0.toReal
            ≤ (C : ℝ) * δ ^ (-((n + 1 : ℝ) / p)) := h'
          _ ≤ ((C : ℝ) + 1) * δ ^ (-((n + 1 : ℝ) / p)) := by gcongr; linarith
    linarith
  have heq_exp : (n + 1 : ℝ) - 2 * a + (n + 1 : ℝ) / q = (n + 1 : ℝ) / p := le_antisymm hle2 hle1
  have : (n + 1 : ℝ) * (1 - 1 / p + 1 / q) = (n + 1 : ℝ) - (n + 1 : ℝ) / p + (n + 1 : ℝ) / q := by ring
  linarith

private lemma part2 {n : ℕ} (hn : 1 ≤ n) {a p q : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (hq : 0 < q)
    {C : ℝ≥0} (hB : ∀ f : ST n → ℝ≥0∞, Measurable f →
      (∫⁻ z, conv a f z ^ q) ^ (1 / q) ≤ C * (∫⁻ z, f z ^ p) ^ (1 / p)) :
    a < 1 := by
  by_contra hge
  push Not at hge
  have hp0 : 0 < p := by linarith
  let A : Set (ST n) := {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (-1) 1} ×ˢ Set.Icc (-1) 1
  have hA_meas : MeasurableSet A := by
    refine MeasurableSet.prod ?_ measurableSet_Icc
    have : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (-1) 1} =
        ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) => x i) ⁻¹' Set.Icc (-1) 1 := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable
  have hA_vol : volume A = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := by
    rw [show A = _ from rfl, Measure.volume_eq_prod, Measure.prod_prod,
      volume_eucl_box (fun _ => -1) (fun _ => 1), Real.volume_Icc]
    simp [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), pow_succ]
    norm_num
  let i0 : Fin n := ⟨0, by omega⟩
  let X1 : Set (EuclideanSpace ℝ (Fin n)) :=
    {x : EuclideanSpace ℝ (Fin n) | x i0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 8) ∧
      ∀ i : Fin n, i ≠ i0 → x i ∈ Set.Icc 0 (1 / (4 * (n : ℝ)))}
  have hX1_meas : MeasurableSet X1 := by
    have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x i0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 8)} :=
      measurableSet_Icc.preimage (EuclideanSpace.proj i0).continuous.measurable
    have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, i ≠ i0 → x i ∈ Set.Icc (0 : ℝ) (1 / (4 * (n : ℝ)))} := by
      have : {x : EuclideanSpace ℝ (Fin n) |
          ∀ i : Fin n, i ≠ i0 → x i ∈ Set.Icc (0 : ℝ) (1 / (4 * (n : ℝ)))} =
          ⋂ i : Fin n, ⋂ (_ : i ≠ i0),
            (fun x : EuclideanSpace ℝ (Fin n) => x i) ⁻¹' Set.Icc (0 : ℝ) (1 / (4 * (n : ℝ))) := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable
    exact h1.inter h2
  have hX1_pos : 0 < volume X1 := by
    let lo : Fin n → ℝ := fun i => if i = i0 then 1 / 4 else 0
    let hi : Fin n → ℝ := fun i => if i = i0 then 3 / 8 else 1 / (4 * (n : ℝ))
    have hset : X1 = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (lo i) (hi i)} := by
      ext x; simp only [X1, Set.mem_ofPred_eq, lo, hi]
      constructor
      · rintro ⟨h0, ho⟩ i; by_cases h : i = i0 <;> [subst h; skip] <;> simp_all
      · intro h; exact ⟨by simpa using h i0, fun i hi0 => by simpa [hi0] using h i⟩
    rw [hset, volume_eucl_box lo hi]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    refine (ENNReal.ofReal_pos.mpr ?_).ne'
    by_cases h : i = i0
    · subst h; simp [lo, hi]; norm_num
    · simp [lo, hi, h]; positivity
  let T : Set (ST n) := {u : ST n | u.1 ∈ X1 ∧ u.2 ∈ Set.Ioo ‖u.1‖ (‖u.1‖ + 1 / 8)}
  have hT_meas : MeasurableSet T :=
    ((hX1_meas.preimage measurable_fst).inter
      ((measurableSet_lt (continuous_norm.comp continuous_fst).measurable measurable_snd).inter
       (measurableSet_lt measurable_snd ((continuous_norm.comp continuous_fst).add continuous_const).measurable)))
  have hK_inf : ∫⁻ u in T, K a u = ⊤ := by
    have hslice : ∀ x ∈ X1, (⊤ : ℝ≥0∞) ≤ ∫⁻ t in Set.Ioo ‖x‖ (‖x‖ + 1 / 8), K a (x, t) := by
      intro x hx
      have hx_norm : ‖x‖ ≤ 5 / 8 := by
        have hsq : ‖x‖ ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin n, ‖x i‖ ^ 2
              = ‖x i0‖ ^ 2 + ∑ i ∈ Finset.univ.erase i0, ‖x i‖ ^ 2 :=
                (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)).symm
            _ ≤ (3 / 8 : ℝ) ^ 2 + ∑ _i ∈ Finset.univ.erase i0, (1 / (4 * (n : ℝ))) ^ 2 := by
                have h0 : ‖x i0‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
                  have ⟨hl, hr⟩ := hx.1; rw [Real.norm_eq_abs, sq_abs]; nlinarith
                have hr : ∑ i ∈ Finset.univ.erase i0, ‖x i‖ ^ 2 ≤
                    ∑ _i ∈ Finset.univ.erase i0, (1 / (4 * (n : ℝ))) ^ 2 := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have ⟨hl, hr⟩ := hx.2 i (Finset.ne_of_mem_erase hi)
                  rw [Real.norm_eq_abs, sq_abs]; nlinarith
                linarith
            _ = (3 / 8 : ℝ) ^ 2 + ((n - 1 : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) ^ 2 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
                  Finset.card_fin, nsmul_eq_mul]
            _ ≤ (5 / 8 : ℝ) ^ 2 := by
                have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
                have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
                have hterm : ((n - 1 : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) ^ 2 ≤ 1 / 16 := by
                  calc ((n - 1 : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) ^ 2
                      ≤ (n : ℝ) * (1 / (4 * (n : ℝ))) ^ 2 := by gcongr
                    _ = 1 / (16 * (n : ℝ)) := by field_simp; ring
                    _ ≤ 1 / 16 := by
                        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                linarith
        nlinarith [norm_nonneg x]
      have h1d : ∫⁻ s in Set.Ioo (0 : ℝ) (1 / 8), ENNReal.ofReal ((2 * s) ^ (-a)) = ⊤ := by
        let J : ℕ → Set ℝ := fun k => Set.Ioc (1 / (16 * (2 : ℝ) ^ (k + 1))) (1 / (16 * (2 : ℝ) ^ k))
        have hJ_meas : ∀ k, MeasurableSet (J k) := fun _ => measurableSet_Ioc
        have hJ_disj : Pairwise (Function.onFun Disjoint J) := by
          intro j k hjk
          rw [Function.onFun, Set.disjoint_left]
          intro s hj hk
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have : 1 / (16 * (2 : ℝ) ^ k) ≤ 1 / (16 * (2 : ℝ) ^ (j + 1)) := by gcongr
            linarith [hj.1, hk.2]
          · have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ j :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have : 1 / (16 * (2 : ℝ) ^ j) ≤ 1 / (16 * (2 : ℝ) ^ (k + 1)) := by gcongr
            linarith [hk.1, hj.2]
        have hJ_sub : ⋃ k : ℕ, J k ⊆ Set.Ioo (0 : ℝ) (1 / 8) := by
          rintro s hs
          obtain ⟨k, hlo, hhi⟩ := Set.mem_iUnion.mp hs
          refine ⟨lt_trans (by positivity) hlo, ?_⟩
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have h16 : 1 / (16 * (2 : ℝ) ^ k) ≤ 1 / 16 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hterm : ∀ k : ℕ, ENNReal.ofReal (1 / 4 : ℝ) ≤
            ∫⁻ s in J k, ENNReal.ofReal ((2 * s) ^ (-a)) := by
          intro k
          have hhi_pos : 0 < 1 / (16 * (2 : ℝ) ^ k) := by positivity
          have hhi_le : 2 * (1 / (16 * (2 : ℝ) ^ k)) ≤ 1 := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have : 1 / (16 * (2 : ℝ) ^ k) ≤ 1 / 16 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          calc ENNReal.ofReal (1 / 4 : ℝ)
              ≤ ENNReal.ofReal ((2 * (1 / (16 * (2 : ℝ) ^ k))) ^ (-a) *
                  (1 / (16 * (2 : ℝ) ^ (k + 1)))) := by
                apply ENNReal.ofReal_le_ofReal
                have hrp : (2 * (1 / (16 * (2 : ℝ) ^ k)))⁻¹ ≤
                    (2 * (1 / (16 * (2 : ℝ) ^ k))) ^ (-a) := by
                  rw [← Real.rpow_neg_one]
                  exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hhi_le (by linarith)
                have hmul : (2 * (1 / (16 * (2 : ℝ) ^ k)))⁻¹ * (1 / (16 * (2 : ℝ) ^ (k + 1))) = 1 / 4 := by
                  rw [pow_succ]; field_simp; ring
                exact hmul ▸ mul_le_mul_of_nonneg_right hrp (by positivity)
            _ = ENNReal.ofReal ((2 * (1 / (16 * (2 : ℝ) ^ k))) ^ (-a)) * volume (J k) := by
                rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
                congr 1
                rw [Real.volume_Ioc]
                congr 1
                rw [pow_succ]; field_simp; ring
            _ = ∫⁻ _s in J k, ENNReal.ofReal ((2 * (1 / (16 * (2 : ℝ) ^ k))) ^ (-a)) := by
                rw [setLIntegral_const]
            _ ≤ ∫⁻ s in J k, ENNReal.ofReal ((2 * s) ^ (-a)) := by
                refine setLIntegral_mono' (hJ_meas k) fun s hs => ENNReal.ofReal_le_ofReal ?_
                have hs0 : 0 < s := lt_trans (by positivity) hs.1
                exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hs.2]) (by linarith)
        have hsum_top : ∑' _k : ℕ, ENNReal.ofReal (1 / 4 : ℝ) = ⊤ := by
          rw [ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
        have hge : ⊤ ≤ ∫⁻ s in Set.Ioo (0 : ℝ) (1 / 8), ENNReal.ofReal ((2 * s) ^ (-a)) := by
          calc ⊤ = ∑' _k : ℕ, ENNReal.ofReal (1 / 4 : ℝ) := hsum_top.symm
            _ ≤ ∑' k : ℕ, ∫⁻ s in J k, ENNReal.ofReal ((2 * s) ^ (-a)) := ENNReal.tsum_le_tsum hterm
            _ = ∫⁻ s in ⋃ k : ℕ, J k, ENNReal.ofReal ((2 * s) ^ (-a)) :=
                (lintegral_iUnion hJ_meas hJ_disj _).symm
            _ ≤ ∫⁻ s in Set.Ioo (0 : ℝ) (1 / 8), ENNReal.ofReal ((2 * s) ^ (-a)) :=
                lintegral_mono_set hJ_sub
        exact top_unique hge
      have hge_s : ∫⁻ s in Set.Ioo (0 : ℝ) (1 / 8), ENNReal.ofReal ((2 * s) ^ (-a)) ≤
          ∫⁻ t in Set.Ioo ‖x‖ (‖x‖ + 1 / 8), K a (x, t) := by
        have hshift := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
          (fun t => (Set.Ioo ‖x‖ (‖x‖ + 1 / 8)).indicator (fun t => K a (x, t)) t) ‖x‖
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← hshift]
        refine lintegral_mono fun s => ?_
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) (1 / 8)
        · have ht : ‖x‖ + s ∈ Set.Ioo ‖x‖ (‖x‖ + 1 / 8) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          rw [Set.indicator_of_mem hs, Set.indicator_of_mem ht]
          unfold K
          have hval : |‖x‖ ^ 2 - (‖x‖ + s) ^ 2| = s * (2 * ‖x‖ + s) := by
            rw [show ‖x‖ ^ 2 - (‖x‖ + s) ^ 2 = -(s * (2 * ‖x‖ + s)) by ring,
              abs_of_neg (by nlinarith [hs.1, norm_nonneg x]), neg_neg]
          rw [show |‖(x, ‖x‖ + s).1‖ ^ 2 - (x, ‖x‖ + s).2 ^ 2| = s * (2 * ‖x‖ + s) from hval,
            ENNReal.ofReal_rpow_of_pos (by nlinarith [hs.1, norm_nonneg x])]
          apply ENNReal.ofReal_le_ofReal
          exact Real.rpow_le_rpow_of_nonpos (by nlinarith [hs.1, norm_nonneg x])
            (by nlinarith [hs.1, hs.2, hx_norm]) (by linarith)
        · rw [Set.indicator_of_notMem (by simpa [one_div] using hs)]
          exact zero_le
      rw [h1d] at hge_s
      exact hge_s
    rw [Measure.volume_eq_prod, ← lintegral_indicator hT_meas, lintegral_prod]
    · have hge : ∫⁻ x in X1, (⊤ : ℝ≥0∞) ≤
          ∫⁻ x, ∫⁻ t, T.indicator (K a) (x, t) := by
        calc ∫⁻ x in X1, (⊤ : ℝ≥0∞)
            ≤ ∫⁻ x in X1, ∫⁻ t, T.indicator (K a) (x, t) := by
              refine setLIntegral_mono' hX1_meas fun x hx => ?_
              have : (fun t => T.indicator (K a) (x, t)) =
                  (Set.Ioo ‖x‖ (‖x‖ + 1 / 8)).indicator (fun t => K a (x, t)) := by
                funext t
                by_cases ht : t ∈ Set.Ioo ‖x‖ (‖x‖ + 1 / 8)
                · have hT' : (x, t) ∈ T := ⟨hx, ht⟩
                  rw [Set.indicator_of_mem hT', Set.indicator_of_mem ht]
                · have hT' : (x, t) ∉ T := fun h => ht h.2
                  rw [Set.indicator_of_notMem hT', Set.indicator_of_notMem ht]
              rw [this, lintegral_indicator measurableSet_Ioo]
              exact hslice x hx
          _ ≤ ∫⁻ x, ∫⁻ t, T.indicator (K a) (x, t) := setLIntegral_le_lintegral _ _
      rw [setLIntegral_const, ENNReal.top_mul hX1_pos.ne'] at hge
      exact top_unique hge
    · have hK_meas : Measurable (K a : ST n → ℝ≥0∞) := by
        unfold K
        exact ((continuous_norm.comp continuous_fst |>.pow 2 |>.sub (continuous_snd.pow 2)).abs.measurable.ennreal_ofReal).pow_const (-a)
      exact (hK_meas.indicator hT_meas).aemeasurable
  let B0 : Set (ST n) := Bset n (1 / 4)
  have hconv_top : ∀ z ∈ B0, conv a (A.indicator 1) z = ⊤ := by
    intro z hz
    have hsub : ∀ u ∈ T, z - u ∈ A := by
      intro u hu
      refine ⟨fun i => ?_, ?_⟩
      · have hzi := hz.1 i
        change -1 ≤ z.1 i - u.1 i ∧ z.1 i - u.1 i ≤ 1
        by_cases hi : i = i0
        · subst hi; have hui := hu.1.1; constructor <;> linarith [hzi.1, hzi.2, hui.1, hui.2]
        · have hui := hu.1.2 i hi
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have hhi : 1 / (4 * (n : ℝ)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          constructor <;> linarith [hzi.1, hzi.2, hui.1, hui.2]
      · have hu_norm : ‖u.1‖ ≤ 5 / 8 := by
          have hsq : ‖u.1‖ ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ i : Fin n, ‖u.1 i‖ ^ 2
                = ‖u.1 i0‖ ^ 2 + ∑ i ∈ Finset.univ.erase i0, ‖u.1 i‖ ^ 2 :=
                  (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)).symm
              _ ≤ (3 / 8 : ℝ) ^ 2 + ∑ _i ∈ Finset.univ.erase i0, (1 / (4 * (n : ℝ))) ^ 2 := by
                  have h0 : ‖u.1 i0‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
                    have ⟨hl, hr⟩ := hu.1.1; rw [Real.norm_eq_abs, sq_abs]; nlinarith
                  have hr : ∑ i ∈ Finset.univ.erase i0, ‖u.1 i‖ ^ 2 ≤
                      ∑ _i ∈ Finset.univ.erase i0, (1 / (4 * (n : ℝ))) ^ 2 := by
                    refine Finset.sum_le_sum fun i hi => ?_
                    have ⟨hl, hr⟩ := hu.1.2 i (Finset.ne_of_mem_erase hi)
                    rw [Real.norm_eq_abs, sq_abs]; nlinarith
                  linarith
              _ = (3 / 8 : ℝ) ^ 2 + ((n - 1 : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
                    Finset.card_fin, nsmul_eq_mul]
              _ ≤ (5 / 8 : ℝ) ^ 2 := by
                  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
                  have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
                  have hterm : ((n - 1 : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) ^ 2 ≤ 1 / 16 := by
                    calc ((n - 1 : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) ^ 2
                        ≤ (n : ℝ) * (1 / (4 * (n : ℝ))) ^ 2 := by gcongr
                      _ = 1 / (16 * (n : ℝ)) := by field_simp; ring
                      _ ≤ 1 / 16 := by
                        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                  linarith
          nlinarith [norm_nonneg u.1]
        have hu2 := hu.2
        have hz2 := hz.2
        change -1 ≤ z.2 - u.2 ∧ z.2 - u.2 ≤ 1
        constructor <;> linarith [hu2.1, hu2.2, hz2.1, hz2.2, norm_nonneg u.1]
    have h1 : ∫⁻ u in T, K a u ≤ conv a (A.indicator 1) z := by
      unfold conv
      have hch : ∫⁻ w, A.indicator 1 w * K a (z - w) = ∫⁻ u, A.indicator 1 (z - u) * K a u := by
        have hF_meas : Measurable (fun w : ST n => A.indicator (1 : ST n → ℝ≥0∞) w * K a (z - w)) :=
          (measurable_const.indicator hA_meas).mul
            (((continuous_norm.comp (continuous_const.sub continuous_fst)).pow 2 |>.sub
              ((continuous_const.sub continuous_snd).pow 2)).abs.measurable.ennreal_ofReal.pow_const (-a))
        have hF_meas' : Measurable (fun u : ST n => A.indicator (1 : ST n → ℝ≥0∞) (z - u) * K a u) :=
          ((measurable_const.indicator hA_meas).comp (measurable_const.sub measurable_id)).mul
            (((continuous_norm.comp continuous_fst).pow 2 |>.sub
              (continuous_snd.pow 2)).abs.measurable.ennreal_ofReal.pow_const (-a))
        rw [Measure.volume_eq_prod, lintegral_prod _ hF_meas.aemeasurable,
          lintegral_prod _ hF_meas'.aemeasurable]
        have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
            (∫⁻ t : ℝ, A.indicator (1 : ST n → ℝ≥0∞) (x, t) * K a (z - (x, t))) =
            ∫⁻ s : ℝ, A.indicator (1 : ST n → ℝ≥0∞) (x, z.2 - s) * K a (z.1 - x, s) := fun x => by
          have hs := (lintegral_sub_left_eq_self (μ := (volume : Measure ℝ))
            (fun t => A.indicator (1 : ST n → ℝ≥0∞) (x, t) * K a (z.1 - x, z.2 - t)) z.2).symm
          calc ∫⁻ t : ℝ, A.indicator (1 : ST n → ℝ≥0∞) (x, t) * K a (z - (x, t))
              = ∫⁻ t : ℝ, A.indicator (1 : ST n → ℝ≥0∞) (x, t) * K a (z.1 - x, z.2 - t) := rfl
            _ = ∫⁻ s : ℝ, A.indicator (1 : ST n → ℝ≥0∞) (x, z.2 - s) * K a (z.1 - x, z.2 - (z.2 - s)) := hs
            _ = ∫⁻ s : ℝ, A.indicator (1 : ST n → ℝ≥0∞) (x, z.2 - s) * K a (z.1 - x, s) := by
                refine lintegral_congr fun s => by rw [sub_sub_cancel]
        simp_rw [hinner]
        have houter := lintegral_sub_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
          (fun x => ∫⁻ s : ℝ, A.indicator (1 : ST n → ℝ≥0∞) (x, z.2 - s) * K a (z.1 - x, s)) z.1
        have houter' : (∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ s : ℝ,
            A.indicator (1 : ST n → ℝ≥0∞) (x, z.2 - s) * K a (z.1 - x, s)) =
            ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ s : ℝ,
              A.indicator (1 : ST n → ℝ≥0∞) (z.1 - x, z.2 - s) * K a (x, s) := by
          simpa [sub_sub_cancel] using houter.symm
        rw [houter']
        rfl
      rw [hch]
      calc ∫⁻ u in T, K a u
          ≤ ∫⁻ u in T, A.indicator 1 (z - u) * K a u :=
            setLIntegral_mono' hT_meas fun u hu => by simp [Set.indicator_of_mem (hsub u hu)]
        _ ≤ ∫⁻ u, A.indicator 1 (z - u) * K a u := setLIntegral_le_lintegral _ _
    rw [hK_inf] at h1
    exact top_unique h1
  have hB0_pos : 0 < volume B0 := by
    rw [volume_Bset n (by norm_num)]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hlhs_top : (∫⁻ z, conv a (A.indicator 1) z ^ q) ^ (1 / q) = ⊤ := by
    have h1 : ∫⁻ z in B0, (⊤ : ℝ≥0∞) ≤ ∫⁻ z, conv a (A.indicator 1) z ^ q := by
      calc ∫⁻ z in B0, (⊤ : ℝ≥0∞)
          ≤ ∫⁻ z in B0, conv a (A.indicator 1) z ^ q :=
            setLIntegral_mono' (measurableSet_Bset n _) fun z hz => by
              rw [hconv_top z hz, ENNReal.top_rpow_of_pos hq]
        _ ≤ ∫⁻ z, conv a (A.indicator 1) z ^ q := setLIntegral_le_lintegral _ _
    rw [setLIntegral_const, ENNReal.top_mul hB0_pos.ne'] at h1
    rw [top_unique h1, ENNReal.top_rpow_of_pos (by positivity)]
  have h := hB (A.indicator 1) (measurable_const.indicator hA_meas)
  rw [hlhs_top, norm_indicator_eq hp0 hA_meas, hA_vol] at h
  have hfin : (C : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) ^ (1 / p) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  exact not_lt_of_ge h hfin

private lemma part3 {n : ℕ} (hn : 1 ≤ n) {a p q : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (hq : 0 < q)
    {C : ℝ≥0} (hB : ∀ f : ST n → ℝ≥0∞, Measurable f →
      (∫⁻ z, conv a f z ^ q) ^ (1 / q) ≤ C * (∫⁻ z, f z ^ p) ^ (1 / p)) :
    (n + 1 : ℝ) / p ≤ (n + 1 : ℝ) - a + 1 / q := by
  have hp0 : 0 < p := by linarith
  let M : ℝ := 10 * ((n + 4 : ℝ) ^ 2)
  have hM_pos : 0 < M := by positivity
  let D : ℝ := ((C : ℝ) + 1) * M ^ a
  have hD_pos : 0 < D := by positivity
  refine exp_ge_of_le_small hD_pos fun δ hδ0 hδ1 => ?_
  have hlow := norm_conv_indicator_ge (a := a) hq (measurableSet_Bset n δ)
    (measurableSet_Sset n hn δ) (c := ENNReal.ofReal ((M * δ) ^ (-a)))
    (fun z hz w hw => K_lower_on_S_B hn ha hδ0 hδ1 hz hw)
  have hup := hB ((Bset n δ).indicator 1) (measurable_const.indicator (measurableSet_Bset n δ))
  rw [norm_indicator_eq hp0 (measurableSet_Bset n δ)] at hup
  have htot := hlow.trans hup
  rw [volume_Bset n hδ0.le, volume_Sset n hn hδ0.le] at htot
  have hlhs_eq : ENNReal.ofReal ((M * δ) ^ (-a)) * ENNReal.ofReal (δ ^ (n + 1)) *
      ENNReal.ofReal δ ^ (1 / q) =
      ENNReal.ofReal (M ^ (-a) * δ ^ ((n + 1 : ℝ) - a + 1 / q)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hδ0.le (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow hM_pos.le hδ0.le, ← Real.rpow_natCast δ (n + 1)]
    congr 1
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← Real.rpow_add hδ0, ← Real.rpow_add hδ0]
    congr 1; push_cast; ring
  have hrhs_eq : (C : ℝ≥0∞) * ENNReal.ofReal (δ ^ (n + 1)) ^ (1 / p) =
      ENNReal.ofReal ((C : ℝ) * δ ^ ((n + 1 : ℝ) / p)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hδ0.le _) (by positivity),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
      ← Real.rpow_natCast δ (n + 1), ← Real.rpow_mul hδ0.le]
    push_cast; ring_nf
  rw [hlhs_eq, hrhs_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at htot
  have hmul := mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg hM_pos.le a)
  rw [← mul_assoc, ← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  calc δ ^ ((n + 1 : ℝ) - a + 1 / q)
      ≤ M ^ a * ((C : ℝ) * δ ^ ((n + 1 : ℝ) / p)) := hmul
    _ ≤ D * δ ^ ((n + 1 : ℝ) / p) := by
        simp only [D]
        have : M ^ a * (C : ℝ) ≤ ((C : ℝ) + 1) * M ^ a := by nlinarith [Real.rpow_pos_of_pos hM_pos a]
        nlinarith [Real.rpow_pos_of_pos hδ0 ((n + 1 : ℝ) / p)]

private lemma part4 {n : ℕ} (hn : 1 ≤ n) {a p q : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (hq : 0 < q)
    {C : ℝ≥0} (hB : ∀ f : ST n → ℝ≥0∞, Measurable f →
      (∫⁻ z, conv a f z ^ q) ^ (1 / q) ≤ C * (∫⁻ z, f z ^ p) ^ (1 / p)) :
    1 / p ≤ 1 - a + (n + 1 : ℝ) / q := by
  have hp0 : 0 < p := by linarith
  let M : ℝ := 10 * ((n + 4 : ℝ) ^ 2)
  have hM_pos : 0 < M := by positivity
  let D : ℝ := ((C : ℝ) + 1) * M ^ a
  have hD_pos : 0 < D := by positivity
  refine exp_ge_of_le_small hD_pos fun δ hδ0 hδ1 => ?_
  have hsym : ∀ z ∈ Bset n δ, ∀ w ∈ Sset n hn δ, ENNReal.ofReal ((M * δ) ^ (-a)) ≤ K a (z - w) := by
    intro z hz w hw
    have hK_eq : K a (z - w) = K a (w - z) := by
      unfold K
      have h1 : ‖(z - w).1‖ = ‖(w - z).1‖ := norm_sub_rev z.1 w.1
      have h2 : (z - w).2 ^ 2 = (w - z).2 ^ 2 := by change (z.2 - w.2) ^ 2 = (w.2 - z.2) ^ 2; ring
      rw [h1, h2]
    rw [hK_eq]
    exact K_lower_on_S_B hn ha hδ0 hδ1 hw hz
  have hlow := norm_conv_indicator_ge (a := a) hq (measurableSet_Sset n hn δ)
    (measurableSet_Bset n δ) (c := ENNReal.ofReal ((M * δ) ^ (-a))) hsym
  have hup := hB ((Sset n hn δ).indicator 1) (measurable_const.indicator (measurableSet_Sset n hn δ))
  rw [norm_indicator_eq hp0 (measurableSet_Sset n hn δ)] at hup
  have htot := hlow.trans hup
  rw [volume_Sset n hn hδ0.le, volume_Bset n hδ0.le] at htot
  have hlhs_eq : ENNReal.ofReal ((M * δ) ^ (-a)) * ENNReal.ofReal δ *
      ENNReal.ofReal (δ ^ (n + 1)) ^ (1 / q) =
      ENNReal.ofReal (M ^ (-a) * δ ^ (1 - a + (n + 1 : ℝ) / q)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hδ0.le _) (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow hM_pos.le hδ0.le, ← Real.rpow_natCast δ (n + 1), ← Real.rpow_mul hδ0.le]
    congr 1
    rw [mul_assoc, mul_assoc]
    congr 1
    push_cast
    rw [show δ * δ ^ (((n : ℝ) + 1) * (1 / q)) = δ ^ (1 : ℝ) * δ ^ (((n : ℝ) + 1) * (1 / q)) by rw [Real.rpow_one],
      ← Real.rpow_add hδ0, ← Real.rpow_add hδ0]
    congr 1; ring
  have hrhs_eq : (C : ℝ≥0∞) * ENNReal.ofReal δ ^ (1 / p) =
      ENNReal.ofReal ((C : ℝ) * δ ^ (1 / p)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hδ0.le (by positivity),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
  rw [hlhs_eq, hrhs_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at htot
  have hmul := mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg hM_pos.le a)
  rw [← mul_assoc, ← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  calc δ ^ (1 - a + (n + 1 : ℝ) / q)
      ≤ M ^ a * ((C : ℝ) * δ ^ (1 / p)) := hmul
    _ ≤ D * δ ^ (1 / p) := by
        simp only [D]
        have : M ^ a * (C : ℝ) ≤ ((C : ℝ) + 1) * M ^ a := by nlinarith [Real.rpow_pos_of_pos hM_pos a]
        nlinarith [Real.rpow_pos_of_pos hδ0 (1 / p)]

end OMA.S_arxiv_2202_13584_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13584.main := by
  intro n a p q hn ha hp hq ⟨C, hB⟩
  have h1 := OMA.S_arxiv_2202_13584_Proof.part1 hn ha hp hq hB
  have h2 := OMA.S_arxiv_2202_13584_Proof.part2 hn ha hp hq hB
  have h3 := OMA.S_arxiv_2202_13584_Proof.part3 hn ha hp hq hB
  have h4 := OMA.S_arxiv_2202_13584_Proof.part4 hn ha hp hq hB
  refine ⟨h1, h2, ?_, h3, h4⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hn1]
  linarith
