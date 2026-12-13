import OMAStatements.S_mo_396893

theorem OMA.solution : type_of% @OMA.S_mo_396893.main := by
  intro Prog _ evWrite
  dsimp only
  let ω₁ : Ordinal.{0} := (Cardinal.aleph 1).ord
  let W : Ordinal.{0} → Set (ℕ → Bool) := fun γ => {x | ∃ p : Prog, evWrite p γ = some x}
  have hW_count : ∀ γ : Ordinal.{0}, (W γ).Countable := by
    intro γ
    have hsub : W γ ⊆ (fun o : Option (ℕ → Bool) => o.getD (fun _ => false)) ''
        Set.range (fun p : Prog => evWrite p γ) := by
      rintro x ⟨p, hp⟩
      exact ⟨some x, ⟨p, hp⟩, rfl⟩
    exact ((Set.countable_range _).image _).mono hsub
  have huncount : ¬ Countable (Set.Iio ω₁) := by
    intro hc
    have hle : Cardinal.mk (Set.Iio ω₁) ≤ Cardinal.aleph0.{1} :=
      Cardinal.mk_le_aleph0_iff.mpr hc
    rw [Cardinal.mk_Iio_ordinal] at hle
    have hcard : ω₁.card = Cardinal.aleph 1 := Cardinal.card_ord (Cardinal.aleph 1)
    rw [hcard] at hle
    have hlt : Cardinal.aleph0.{0} < Cardinal.aleph 1 := Cardinal.aleph0_lt_aleph_one
    have hlt' : Cardinal.lift.{1} Cardinal.aleph0.{0} < Cardinal.lift.{1} (Cardinal.aleph 1) :=
      Cardinal.lift_lt.mpr hlt
    rw [Cardinal.lift_aleph0] at hlt'
    exact not_le_of_gt hlt' hle
  refine ⟨hW_count, huncount, ?_⟩
  intro code hinj hwrite
  by_contra hnot
  have hmem : ∀ β : Set.Iio ω₁, code β ∈ W ω₁ := by
    intro β
    rcases hwrite β with ⟨α, hα, hcode⟩
    by_contra hnout
    exact hnot ⟨α, code β, hα, hcode, hnout⟩
  haveI : Countable (W ω₁) := (hW_count ω₁).to_subtype
  let f : Set.Iio ω₁ → W ω₁ := fun β => ⟨code β, hmem β⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact hinj (congrArg Subtype.val hab)
  exact huncount hf_inj.countable
