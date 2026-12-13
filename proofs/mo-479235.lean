import OMAStatements.S_mo_479235

/-!
Proof for MathOverflow 479235: for any bounded sequence `f : ℕ → E` in a real normed space,
`F h = limsup ‖f i - h‖` is 1-Lipschitz and convex on `E`.
Credit: @yhay81
-/

open Filter OMA.S_mo_479235

theorem OMA.solution : type_of% @OMA.S_mo_479235.main := by
  intro E _ _ f ⟨R, hR⟩
  have hbdd_above : ∀ h : E, IsBoundedUnder (· ≤ ·) atTop (fun i => ‖f i - h‖) := by
    intro h
    refine ⟨R + ‖h‖, eventually_map.mpr (Eventually.of_forall fun i => ?_)⟩
    exact (norm_sub_le (f i) h).trans (by linarith [hR i])
  have hbdd_below : ∀ h : E, IsCoboundedUnder (· ≤ ·) atTop (fun i => ‖f i - h‖) := by
    intro h
    exact isCoboundedUnder_le_of_le atTop (fun i => norm_nonneg (f i - h))
  have hlip_one : ∀ h₁ h₂ : E, asympRadius f h₁ ≤ asympRadius f h₂ + ‖h₁ - h₂‖ := by
    intro h₁ h₂
    apply le_of_forall_pos_le_add
    intro ε hε
    have hev : ∀ᶠ i in atTop, ‖f i - h₂‖ < asympRadius f h₂ + ε :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right (asympRadius f h₂) hε) (hbdd_above h₂)
    refine limsup_le_of_le (hbdd_below h₁) ?_
    filter_upwards [hev] with i hi
    have htri : ‖f i - h₁‖ ≤ ‖f i - h₂‖ + ‖h₁ - h₂‖ := by
      calc ‖f i - h₁‖ = ‖(f i - h₂) + (h₂ - h₁)‖ := by abel_nf
        _ ≤ ‖f i - h₂‖ + ‖h₂ - h₁‖ := norm_add_le _ _
        _ = ‖f i - h₂‖ + ‖h₁ - h₂‖ := by rw [norm_sub_rev h₂ h₁]
    linarith
  constructor
  · intro h₁ h₂
    rw [abs_le]
    constructor
    · have := hlip_one h₂ h₁
      rw [norm_sub_rev] at this
      linarith
    · linarith [hlip_one h₁ h₂]
  · refine ⟨convex_univ, fun h₁ _ h₂ _ a b ha hb hab => ?_⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    have hev1 : ∀ᶠ i in atTop, ‖f i - h₁‖ < asympRadius f h₁ + ε :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right (asympRadius f h₁) hε) (hbdd_above h₁)
    have hev2 : ∀ᶠ i in atTop, ‖f i - h₂‖ < asympRadius f h₂ + ε :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right (asympRadius f h₂) hε) (hbdd_above h₂)
    refine limsup_le_of_le (hbdd_below (a • h₁ + b • h₂)) ?_
    filter_upwards [hev1, hev2] with i hi1 hi2
    have hdecomp : f i - (a • h₁ + b • h₂) = a • (f i - h₁) + b • (f i - h₂) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    have htri : ‖f i - (a • h₁ + b • h₂)‖ ≤ a * ‖f i - h₁‖ + b * ‖f i - h₂‖ := by
      rw [hdecomp]
      calc ‖a • (f i - h₁) + b • (f i - h₂)‖
          ≤ ‖a • (f i - h₁)‖ + ‖b • (f i - h₂)‖ := norm_add_le _ _
        _ = a * ‖f i - h₁‖ + b * ‖f i - h₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
    have h1 : a * ‖f i - h₁‖ ≤ a * (asympRadius f h₁ + ε) :=
      mul_le_mul_of_nonneg_left hi1.le ha
    have h2 : b * ‖f i - h₂‖ ≤ b * (asympRadius f h₂ + ε) :=
      mul_le_mul_of_nonneg_left hi2.le hb
    simp only [smul_eq_mul]
    nlinarith
