import OMAStatements.S_mo_191564

theorem OMA.solution : type_of% @OMA.S_mo_191564.main := by
  intro k _ A0 B0 H1 A1 B1 _ _ _ _ _ _ _ _ _ _ f0 i p f1 h01 h12 h23
  have hker_i : LinearMap.ker i = LinearMap.range f0 := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    exact h01 x
  have hker_p : LinearMap.ker p = LinearMap.range i := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    exact h12 x
  have hrange_p : LinearMap.range p = LinearMap.ker f1 := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    exact (h23 x).symm
  let i_bar : (B0 ⧸ LinearMap.range f0) →ₗ[k] H1 :=
    Submodule.liftQ (LinearMap.range f0) i (le_of_eq hker_i.symm)
  let p_bar : H1 →ₗ[k] LinearMap.ker f1 :=
    p.codRestrict (LinearMap.ker f1) (fun x => (h23 (p x)).mpr ⟨x, rfl⟩)
  have hi_inj : Function.Injective i_bar := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hbi : i b = 0 := by simpa [i_bar] using hq
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by rw [← hker_i]; exact hbi)
  have hp_surj : Function.Surjective p_bar := by
    rintro ⟨a, ha⟩
    obtain ⟨x, rfl⟩ := (h23 a).mp ha
    exact ⟨x, rfl⟩
  have hex_bar : ∀ x : H1, x ∈ LinearMap.range i_bar ↔ p_bar x = 0 := by
    intro x
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      apply Subtype.ext
      change p (i b) = 0
      exact (h12 (i b)).mpr ⟨b, rfl⟩
    · intro hx
      have hpx : p x = 0 := congrArg Subtype.val hx
      obtain ⟨b, rfl⟩ := (h12 x).mp hpx
      exact ⟨Submodule.Quotient.mk b, rfl⟩
  refine ⟨⟨i_bar, p_bar, hi_inj, hp_surj, hex_bar⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨hi, hp⟩
      constructor
      · ext a
        exact hi (by simpa [map_zero] using (h12.comp_eq_zero |> fun _ => (h01 (f0 a)).mpr ⟨a, rfl⟩))
      · ext a
        obtain ⟨x, rfl⟩ := hp a
        exact (h23 (p x)).mpr ⟨x, rfl⟩
    · rintro ⟨hf0, hf1⟩
      constructor
      · rw [← LinearMap.ker_eq_bot, hker_i, hf0, LinearMap.range_zero]
      · rw [← LinearMap.range_eq_top, hrange_p, hf1, LinearMap.ker_zero]
  · intro hB0 hA1
    haveI : Module.Finite k B0 := hB0
    haveI : Module.Finite k A1 := hA1
    haveI : Module.Finite k H1 := by
      haveI : Module.Finite k (LinearMap.ker p) := by
        rw [hker_p]; exact inferInstance
      haveI : Module.Finite k (H1 ⧸ LinearMap.ker p) :=
        Module.Finite.of_injective p.quotKerEquivRange.toLinearMap p.quotKerEquivRange.injective
      exact Module.Finite.of_submodule_quotient (LinearMap.ker p)
    have h1 : Module.finrank k (LinearMap.range i) + Module.finrank k (LinearMap.ker i) = Module.finrank k B0 :=
      LinearMap.finrank_range_add_finrank_ker i
    have h2 : Module.finrank k (LinearMap.range p) + Module.finrank k (LinearMap.ker p) = Module.finrank k H1 :=
      LinearMap.finrank_range_add_finrank_ker p
    have h3 : Module.finrank k (LinearMap.range f1) + Module.finrank k (LinearMap.ker f1) = Module.finrank k A1 :=
      LinearMap.finrank_range_add_finrank_ker f1
    rw [hker_i] at h1
    rw [hker_p, hrange_p] at h2
    have hform : Module.finrank k H1 + Module.finrank k (LinearMap.range f0) +
        Module.finrank k (LinearMap.range f1) = Module.finrank k B0 + Module.finrank k A1 := by
      omega
    refine ⟨hform, fun hne => ?_⟩
    rcases hne with hf0 | hf1
    · have hpos : 0 < Module.finrank k (LinearMap.range f0) := by
        apply Module.finrank_pos_iff.mpr
        have hnr : LinearMap.range f0 ≠ ⊥ := by
          intro hbot; apply hf0; ext a
          have : f0 a ∈ LinearMap.range f0 := ⟨a, rfl⟩
          rwa [hbot, Submodule.mem_bot] at this
        exact Submodule.nontrivial_iff_ne_bot.mpr hnr
      omega
    · have hpos : 0 < Module.finrank k (LinearMap.range f1) := by
        apply Module.finrank_pos_iff.mpr
        have hnr : LinearMap.range f1 ≠ ⊥ := by
          intro hbot; apply hf1; ext a
          have : f1 a ∈ LinearMap.range f1 := ⟨a, rfl⟩
          rwa [hbot, Submodule.mem_bot] at this
        exact Submodule.nontrivial_iff_ne_bot.mpr hnr
      omega
