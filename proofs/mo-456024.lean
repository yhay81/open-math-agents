import OMAStatements.S_mo_456024
import Mathlib

open MeasureTheory Cardinal

namespace MO456024

private lemma sierpinski_not_nullMeasurable (r : ℝ → ℝ → Prop) (hr : IsWellOrder ℝ r) :
    ¬ NullMeasurableSet {p : ℝ × ℝ | r p.1 p.2} (volume : Measure (ℝ × ℝ)) := by
  intro hnm
  letI : IsWellOrder ℝ r := hr
  have hvol_univ : (volume : Measure ℝ) Set.univ ≠ 0 := by
    simp
  have hA : ∃ A : Set ℝ, (volume : Measure ℝ) A ≠ 0 ∧
      ∀ y ∈ A, (volume : Measure ℝ) {x : ℝ | r x y} = 0 := by
    by_cases h : ∃ c : ℝ, (volume : Measure ℝ) {x : ℝ | r x c} ≠ 0
    · let c₀ := hr.wf.min {c : ℝ | (volume : Measure ℝ) {x : ℝ | r x c} ≠ 0} h
      have hc₀_mem : (volume : Measure ℝ) {x : ℝ | r x c₀} ≠ 0 :=
        WellFounded.min_mem hr.wf _ h
      refine ⟨{x : ℝ | r x c₀}, hc₀_mem, fun y hy => ?_⟩
      by_contra hne
      exact WellFounded.not_lt_min hr.wf _ hne hy
    · push Not at h
      exact ⟨Set.univ, hvol_univ, fun y _ => h y⟩
  rcases hA with ⟨A, hA_ne, hA_zero⟩
  obtain ⟨M, _, hM_meas, hEM_ae⟩ := hnm.exists_measurable_superset_ae_eq
  let D : Set (ℝ × ℝ) := toMeasurable (volume : Measure (ℝ × ℝ)) (symmDiff {p : ℝ × ℝ | r p.1 p.2} M)
  have hD_meas : MeasurableSet D := measurableSet_toMeasurable _ _
  have hD_sub : symmDiff {p : ℝ × ℝ | r p.1 p.2} M ⊆ D := subset_toMeasurable _ _
  have hD_zero : (volume : Measure (ℝ × ℝ)) D = 0 := by
    rw [measure_toMeasurable]
    exact measure_symmDiff_eq_zero_iff.mpr hEM_ae.symm
  have hD_symm : ∫⁻ y : ℝ, (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' D) ∂volume = 0 := by
    rw [← Measure.prod_apply_symm hD_meas]
    simpa [Measure.volume_eq_prod] using hD_zero
  have hN_ae : ∀ᵐ y : ℝ ∂volume, (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' D) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_right hD_meas)).mp hD_symm
  let N : Set ℝ := {y : ℝ | (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' D) ≠ 0}
  have hN_zero : (volume : Measure ℝ) N = 0 := by
    simpa [N, ae_iff] using hN_ae
  let Z : Set ℝ := {y : ℝ | (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' M) = 0}
  have hZ_meas : MeasurableSet Z :=
    measurableSet_eq_fun (measurable_measure_prodMk_right hM_meas) measurable_const
  have hAN_sub_Z : A \ N ⊆ Z := by
    rintro y ⟨hyA, hyN⟩
    have hyD : (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' D) = 0 := by
      simpa [N] using hyN
    have hsub : (fun x => (x, y)) ⁻¹' M ⊆ {x : ℝ | r x y} ∪ (fun x => (x, y)) ⁻¹' D := by
      intro x hxM
      by_cases hxy : r x y
      · exact Or.inl hxy
      · exact Or.inr (hD_sub (Or.inr ⟨hxM, hxy⟩))
    exact measure_mono_null hsub (measure_union_null (hA_zero y hyA) hyD)
  have hZ_ne : (volume : Measure ℝ) Z ≠ 0 := by
    intro hZ0
    have hAN0 : (volume : Measure ℝ) (A \ N) = 0 := measure_mono_null hAN_sub_Z hZ0
    rw [measure_diff_null hN_zero] at hAN0
    exact hA_ne hAN0
  let MZ : Set (ℝ × ℝ) := M ∩ (Set.univ ×ˢ Z)
  have hMZ_meas : MeasurableSet MZ := hM_meas.inter (MeasurableSet.univ.prod hZ_meas)
  have hMZ_zero : (volume : Measure (ℝ × ℝ)) MZ = 0 := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) MZ = 0
    rw [Measure.prod_apply_symm hMZ_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hMZ_meas)).mpr ?_
    refine Filter.Eventually.of_forall fun y => ?_
    dsimp only
    by_cases hyZ : y ∈ Z
    · have : (fun x => (x, y)) ⁻¹' MZ = (fun x => (x, y)) ⁻¹' M := by
        ext x; simp [MZ, hyZ]
      rw [this]; exact hyZ
    · have : (fun x => (x, y)) ⁻¹' MZ = ∅ := by
        ext x; simp [MZ, hyZ]
      rw [this]; simp
  let K : Set (ℝ × ℝ) := MZ ∪ D
  have hK_meas : MeasurableSet K := hMZ_meas.union hD_meas
  have hK_zero : (volume : Measure (ℝ × ℝ)) K = 0 :=
    measure_union_null hMZ_zero hD_zero
  have hK_int : ∫⁻ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' K) ∂volume = 0 := by
    rw [← Measure.prod_apply hK_meas]
    simpa [Measure.volume_eq_prod] using hK_zero
  have hK_ae : ∀ᵐ x : ℝ ∂volume, (volume : Measure ℝ) (Prod.mk x ⁻¹' K) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hK_meas)).mp hK_int
  have hN'_zero : (volume : Measure ℝ) {x : ℝ | (volume : Measure ℝ) (Prod.mk x ⁻¹' K) ≠ 0} = 0 := by
    simpa [ae_iff] using hK_ae
  have hx_exists : ∃ x ∈ A, (volume : Measure ℝ) (Prod.mk x ⁻¹' K) = 0 := by
    by_contra hall
    push Not at hall
    exact hA_ne (measure_mono_null (fun x hx => hall x hx) hN'_zero)
  rcases hx_exists with ⟨x, hxA, hxK⟩
  have hZ_sub : Z ⊆ (Prod.mk x ⁻¹' K) ∪ ({x} ∪ {y : ℝ | r y x}) := by
    intro y hyZ
    rcases trichotomous_of r x y with hxy | rfl | hyx
    · left
      by_cases hMxy : (x, y) ∈ M
      · exact Or.inl ⟨hMxy, trivial, hyZ⟩
      · exact Or.inr (hD_sub (Or.inl ⟨hxy, hMxy⟩))
    · right; left; rfl
    · right; right; exact hyx
  have hZ0 : (volume : Measure ℝ) Z = 0 :=
    measure_mono_null hZ_sub
      (measure_union_null hxK (measure_union_null (by simp) (hA_zero x hxA)))
  exact hZ_ne hZ0

private lemma good_wellorder_iff_ch :
    (∃ r : ℝ → ℝ → Prop, IsWellOrder ℝ r ∧ ∀ a, {x : ℝ | r x a}.Countable) ↔
      (𝔠 : Cardinal.{0}) = ℵ₁ := by
  constructor
  · rintro ⟨r, hr, hcnt⟩
    letI : IsWellOrder ℝ r := hr
    have hle : Ordinal.type r ≤ (ℵ₁ : Cardinal.{0}).ord := by
      by_contra hlt
      push Not at hlt
      obtain ⟨a, ha⟩ := Ordinal.typein_surj r hlt
      have hmk : (Ordinal.typein r a).card = #{x : ℝ | r x a} := Ordinal.card_typein a
      have hle0 : #{x : ℝ | r x a} ≤ ℵ₀ :=
        Cardinal.le_aleph0_iff_set_countable.mpr (hcnt a)
      rw [ha, Cardinal.card_ord] at hmk
      rw [← hmk] at hle0
      have hlt1 : (ℵ₀ : Cardinal.{0}) < ℵ₁ := by
        rw [← Cardinal.succ_aleph0]; exact Order.lt_succ ℵ₀
      exact not_lt_of_ge hle0 hlt1
    have h1 : (𝔠 : Cardinal.{0}) ≤ ℵ₁ := by
      calc (𝔠 : Cardinal.{0}) = #ℝ := Cardinal.mk_real.symm
        _ = (Ordinal.type r).card := (Ordinal.card_type r).symm
        _ ≤ ((ℵ₁ : Cardinal.{0}).ord).card := Ordinal.card_le_card hle
        _ = ℵ₁ := Cardinal.card_ord _
    have h2 : (ℵ₁ : Cardinal.{0}) ≤ 𝔠 := by
      rw [← Cardinal.succ_aleph0]
      exact Order.succ_le_of_lt Cardinal.aleph0_lt_continuum
    exact le_antisymm h1 h2
  · intro hch
    have hmk : #ℝ = #((ℵ₁ : Cardinal.{0}).ord.ToType) := by
      rw [Cardinal.mk_real, hch, Cardinal.mk_ord_toType]
    obtain ⟨e⟩ := Cardinal.eq.mp hmk
    refine ⟨fun x y => e x < e y, ?_, ?_⟩
    · refine { trichotomous := ?_, wf := InvImage.wf e wellFounded_lt }
      intro x y h1 h2
      rcases lt_trichotomy (e x) (e y) with h | h | h
      · exact absurd h h1
      · exact e.injective h
      · exact absurd h h2
    · intro a
      rw [← Cardinal.le_aleph0_iff_set_countable]
      have hsub : e '' {x : ℝ | e x < e a} ⊆ Set.Iio (e a) := by
        rintro _ ⟨x, hx, rfl⟩; exact hx
      have hcard_le : #{x : ℝ | e x < e a} ≤ #(Set.Iio (e a)) := by
        rw [← Cardinal.mk_image_eq e.injective]
        exact Cardinal.mk_le_mk_of_subset hsub
      have hlt : #(Set.Iio (e a)) < ℵ₁ := by
        have h := Cardinal.mk_Iio_lt (e a) (by simp)
        simpa [Cardinal.mk_ord_toType] using h
      have hlt' : #(Set.Iio (e a)) < Order.succ ℵ₀ := by
        rwa [Cardinal.succ_aleph0]
      exact le_trans hcard_le (Order.lt_succ_iff.mp hlt')

end MO456024

theorem OMA.solution : type_of% @OMA.S_mo_456024.main := by
  refine ⟨MO456024.sierpinski_not_nullMeasurable, ?_, MO456024.good_wellorder_iff_ch⟩
  intro G hG ⟨r, hr, hmem⟩
  exact MO456024.sierpinski_not_nullMeasurable r hr (hG _ hmem)
