import OMAStatements.S_mo_215425

open OMA.S_mo_215425

private lemma mem_pos {V : Type} [AddCommGroup V] [Module ℚ V] (σ : V →ₗ[ℚ] V) (v : V) :
    v ∈ posEigenspace V σ ↔ σ v = v := by
  simp [posEigenspace, LinearMap.mem_ker, sub_eq_zero]

private lemma mem_neg {V : Type} [AddCommGroup V] [Module ℚ V] (σ : V →ₗ[ℚ] V) (v : V) :
    v ∈ negEigenspace V σ ↔ σ v = -v := by
  simp [negEigenspace, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]

private lemma invol_apply {V : Type} [AddCommGroup V] [Module ℚ V] {σ : V →ₗ[ℚ] V}
    (hσ : σ.comp σ = LinearMap.id) (v : V) : σ (σ v) = v := by
  have := LinearMap.congr_fun hσ v
  simpa using this

private lemma eig_compl {V : Type} [AddCommGroup V] [Module ℚ V]
    {σ : V →ₗ[ℚ] V} (hσ : σ.comp σ = LinearMap.id) :
    IsCompl (posEigenspace V σ) (negEigenspace V σ) := by
  constructor
  · rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot, mem_pos, mem_neg]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : (2 : ℚ) • v = 0 := by
        rw [two_smul]
        have hvn : v = -v := h1.symm.trans h2
        calc v + v = v + (-v) := congrArg (v + ·) hvn
          _ = 0 := add_neg_cancel v
      exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
    · rintro rfl; simp
  · rw [codisjoint_iff]
    ext v
    simp only [Submodule.mem_top, iff_true]
    have hsplit : v = ((1 / 2 : ℚ) • (v + σ v)) + ((1 / 2 : ℚ) • (v - σ v)) := by
      rw [← smul_add]
      have : v + σ v + (v - σ v) = (2 : ℚ) • v := by
        rw [two_smul]; abel
      rw [this, smul_smul]
      norm_num
    rw [hsplit]
    apply Submodule.add_mem_sup
    · rw [mem_pos, map_smul, map_add, invol_apply hσ, add_comm]
    · rw [mem_neg, map_smul, map_sub, invol_apply hσ, ← smul_neg, neg_sub]

private lemma restrict_inv {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {σ₁ σ₂ : V →ₗ[ℚ] V}
    (h₁ : σ₁.comp σ₁ = LinearMap.id) (h₂ : σ₂.comp σ₂ = LinearMap.id)
    (hcomm : σ₁.comp σ₂ = σ₂.comp σ₁) :
    (∀ (W : Submodule ℚ V),
      (∀ v ∈ W, σ₂ v ∈ W) →
      Module.finrank ℚ W =
        Module.finrank ℚ (W ⊓ posEigenspace V σ₂ : Submodule ℚ V) +
        Module.finrank ℚ (W ⊓ negEigenspace V σ₂ : Submodule ℚ V)) := by
  intro W hW
  let τ : W →ₗ[ℚ] W :=
    { toFun := fun x => ⟨σ₂ x.1, hW x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add σ₂ x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul σ₂ r x.1) }
  have hτ : τ.comp τ = LinearMap.id := by
    ext x
    exact invol_apply h₂ x.1
  have hc := eig_compl hτ
  have hfr : Module.finrank ℚ (posEigenspace W τ) + Module.finrank ℚ (negEigenspace W τ) =
      Module.finrank ℚ W := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (posEigenspace W τ) (negEigenspace W τ)
    rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero] at this
    exact this.symm
  have hp_eq : Module.finrank ℚ (posEigenspace W τ) =
      Module.finrank ℚ (W ⊓ posEigenspace V σ₂ : Submodule ℚ V) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun x => ⟨x.1.1, x.1.2, by
          have := (mem_pos τ x.1).mp x.2
          exact (mem_pos σ₂ x.1.1).mpr (congr_arg Subtype.val this)⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, by
          rw [mem_pos]; exact Subtype.ext ((mem_pos σ₂ x.1).mp x.2.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hn_eq : Module.finrank ℚ (negEigenspace W τ) =
      Module.finrank ℚ (W ⊓ negEigenspace V σ₂ : Submodule ℚ V) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun x => ⟨x.1.1, x.1.2, by
          have := (mem_neg τ x.1).mp x.2
          exact (mem_neg σ₂ x.1.1).mpr (congr_arg Subtype.val this)⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, by
          rw [mem_neg]; exact Subtype.ext ((mem_neg σ₂ x.1).mp x.2.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  omega

theorem OMA.solution : type_of% @OMA.S_mo_215425.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ f s _ x y
    rw [mul_pow]
  · intro K _ f x₀
    dsimp only
    constructor <;> ring
  · intro V _ _ _ σ hσ
    have hc := eig_compl hσ
    refine ⟨hc, ?_⟩
    have := Submodule.finrank_sup_add_finrank_inf_eq (posEigenspace V σ) (negEigenspace V σ)
    rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero] at this
    exact this
  · intro V _ _ _ σ₁ σ₂ h₁ h₂ hcomm
    have hcomm_fn : ∀ v, σ₁ (σ₂ v) = σ₂ (σ₁ v) := fun v => LinearMap.congr_fun hcomm v
    have hpos_stab : ∀ v ∈ posEigenspace V σ₁, σ₂ v ∈ posEigenspace V σ₁ := by
      intro v hv
      rw [mem_pos] at hv ⊢
      rw [hcomm_fn, hv]
    have hneg_stab : ∀ v ∈ negEigenspace V σ₁, σ₂ v ∈ negEigenspace V σ₁ := by
      intro v hv
      rw [mem_neg] at hv ⊢
      rw [hcomm_fn, hv, map_neg]
    have hc1 := eig_compl h₁
    have hV : Module.finrank ℚ V =
        Module.finrank ℚ (posEigenspace V σ₁) + Module.finrank ℚ (negEigenspace V σ₁) := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (posEigenspace V σ₁) (negEigenspace V σ₁)
      rw [hc1.sup_eq_top, hc1.inf_eq_bot, finrank_top, finrank_bot, add_zero] at this
      exact this
    have hp := restrict_inv h₁ h₂ hcomm (posEigenspace V σ₁) hpos_stab
    have hm := restrict_inv h₁ h₂ hcomm (negEigenspace V σ₁) hneg_stab
    have h4 : Module.finrank ℚ V =
        Module.finrank ℚ (posEigenspace V σ₁ ⊓ posEigenspace V σ₂ : Submodule ℚ V) +
        Module.finrank ℚ (posEigenspace V σ₁ ⊓ negEigenspace V σ₂ : Submodule ℚ V) +
        Module.finrank ℚ (negEigenspace V σ₁ ⊓ posEigenspace V σ₂ : Submodule ℚ V) +
        Module.finrank ℚ (negEigenspace V σ₁ ⊓ negEigenspace V σ₂ : Submodule ℚ V) := by omega
    have hpos2_stab : ∀ v ∈ posEigenspace V σ₂, σ₁ v ∈ posEigenspace V σ₂ := by
      intro v hv
      rw [mem_pos] at hv ⊢
      rw [← hcomm_fn, hv]
    have h2split : Module.finrank ℚ (posEigenspace V σ₂) =
        Module.finrank ℚ (posEigenspace V σ₁ ⊓ posEigenspace V σ₂ : Submodule ℚ V) +
        Module.finrank ℚ (negEigenspace V σ₁ ⊓ posEigenspace V σ₂ : Submodule ℚ V) := by
      have h := restrict_inv h₂ h₁ hcomm.symm (posEigenspace V σ₂) hpos2_stab
      rw [inf_comm (posEigenspace V σ₂), inf_comm (posEigenspace V σ₂)] at h
      exact h
    have h12_eq : posEigenspace V (σ₁.comp σ₂) =
        (posEigenspace V σ₁ ⊓ posEigenspace V σ₂) ⊔ (negEigenspace V σ₁ ⊓ negEigenspace V σ₂) := by
      ext v
      simp only [mem_pos, LinearMap.comp_apply, Submodule.mem_sup, Submodule.mem_inf, mem_neg]
      constructor
      · intro hv
        have hsplit : v = ((1 / 2 : ℚ) • (v + σ₁ v)) + ((1 / 2 : ℚ) • (v - σ₁ v)) := by
          rw [← smul_add]
          have : v + σ₁ v + (v - σ₁ v) = (2 : ℚ) • v := by rw [two_smul]; abel
          rw [this, smul_smul]; norm_num
        have h2v : σ₂ v = σ₁ v := by
          have := congr_arg σ₁ hv
          rw [invol_apply h₁] at this
          exact this
        refine ⟨(1 / 2 : ℚ) • (v + σ₁ v), ⟨?_, ?_⟩, (1 / 2 : ℚ) • (v - σ₁ v), ⟨?_, ?_⟩, hsplit.symm⟩
        · rw [map_smul, map_add, invol_apply h₁, add_comm]
        · rw [map_smul, map_add, h2v, ← hcomm_fn, hv, add_comm]
        · rw [map_smul, map_sub, invol_apply h₁, ← smul_neg, neg_sub]
        · rw [map_smul, map_sub, h2v, ← hcomm_fn, hv, ← smul_neg, neg_sub]
      · rintro ⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, rfl⟩
        rw [map_add, map_add, ha2, hb2, ha1, map_neg, hb1, neg_neg]
    have h12_disj : Disjoint (posEigenspace V σ₁ ⊓ posEigenspace V σ₂)
        (negEigenspace V σ₁ ⊓ negEigenspace V σ₂) :=
      hc1.disjoint.mono inf_le_left inf_le_left
    have h12 : Module.finrank ℚ (posEigenspace V (σ₁.comp σ₂)) =
        Module.finrank ℚ (posEigenspace V σ₁ ⊓ posEigenspace V σ₂ : Submodule ℚ V) +
        Module.finrank ℚ (negEigenspace V σ₁ ⊓ negEigenspace V σ₂ : Submodule ℚ V) := by
      have := Submodule.finrank_sup_add_finrank_inf_eq
        (posEigenspace V σ₁ ⊓ posEigenspace V σ₂) (negEigenspace V σ₁ ⊓ negEigenspace V σ₂)
      rw [← h12_eq, h12_disj.eq_bot, finrank_bot, add_zero] at this
      exact this
    exact ⟨h4, by omega⟩
