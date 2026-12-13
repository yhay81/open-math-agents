import OMAStatements.S_mo_308070

open MeasureTheory OMA.S_mo_308070

private lemma isOpen_upward {U : Set FullMeasureSet}
    (hU : @IsOpen FullMeasureSet fullMeasureTopology U) :
    ∀ {X Y : FullMeasureSet}, X.1 ⊆ Y.1 → X ∈ U → Y ∈ U := by
  induction hU with
  | basic s hs =>
    rcases hs with ⟨r, rfl⟩
    intro X Y hXY hr
    exact hXY hr
  | univ =>
    intro _ _ _ _
    trivial
  | inter s t _ _ ihs iht =>
    intro X Y hXY ⟨hXs, hXt⟩
    exact ⟨ihs hXY hXs, iht hXY hXt⟩
  | sUnion S _ ih =>
    intro X Y hXY ⟨s, hsS, hXs⟩
    exact ⟨s, hsS, ih s hsS hXY hXs⟩

theorem OMA.solution : type_of% @OMA.S_mo_308070.main := by
  letI : TopologicalSpace FullMeasureSet := fullMeasureTopology
  constructor
  · refine ⟨fun X Y hXY => ?_⟩
    apply Subtype.ext
    ext r
    have hopen : IsOpen {Z : FullMeasureSet | r ∈ Z.1} :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨r, rfl⟩
    exact hXY.mem_open_iff hopen
  · intro hT1
    let X₀ : FullMeasureSet := ⟨Set.univ \ {(0 : ℝ)}, by
      have hcomp : (Set.univ \ {(0 : ℝ)})ᶜ = {(0 : ℝ)} := by
        ext x
        simp
      rw [hcomp]
      exact measure_singleton 0⟩
    let X₁ : FullMeasureSet := ⟨Set.univ, by simp⟩
    have hsub : X₀.1 ⊆ X₁.1 := Set.subset_univ _
    have hclosed : IsClosed ({X₁} : Set FullMeasureSet) := isClosed_singleton
    have hopen : IsOpen ({X₁}ᶜ : Set FullMeasureSet) := hclosed.isOpen_compl
    have hne : X₀ ≠ X₁ := by
      intro heq
      have h0 : (0 : ℝ) ∈ X₀.1 := by rw [heq]; trivial
      exact h0.2 rfl
    have hmem0 : X₀ ∈ ({X₁}ᶜ : Set FullMeasureSet) := hne
    have hmem1 : X₁ ∈ ({X₁}ᶜ : Set FullMeasureSet) := isOpen_upward hopen hsub hmem0
    exact hmem1 rfl
