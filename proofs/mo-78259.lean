import OMAStatements.S_mo_78259

-- Problem: Unitization of a non-unital normed ℂ-algebra and characters (MathOverflow 78259)
-- Upstream: statements/mo-78259.lean (declaration OMA.S_mo_78259.main)
-- Credit: @yhay81

open OMA.S_mo_78259 in
theorem OMA.solution : type_of% @OMA.S_mo_78259.main := by
  intro L _ _ _ _
  have hext : ∀ φ : L →ₙₐ[ℂ] ℂ, IsUnitalChar (fun a : L × ℂ => φ a.1 + a.2) := by
    intro φ
    refine ⟨by simp, fun a b => ?_, fun z a => ?_, fun a b => ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring
    · simp only [mulU, map_add, map_mul, map_smul, smul_eq_mul]; ring
  refine ⟨by simp [normU], ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    simp only [normU, Prod.fst_add, Prod.snd_add]
    have h1 := norm_add_le a.1 b.1
    have h2 := norm_add_le a.2 b.2
    linarith
  · intro z a
    simp only [normU, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_add]
  · intro a b
    unfold normU mulU
    have h1 : ‖a.1 * b.1 + a.2 • b.1 + b.2 • a.1‖ ≤
        ‖a.1‖ * ‖b.1‖ + ‖a.2‖ * ‖b.1‖ + ‖b.2‖ * ‖a.1‖ := by
      calc ‖a.1 * b.1 + a.2 • b.1 + b.2 • a.1‖
          ≤ ‖a.1 * b.1 + a.2 • b.1‖ + ‖b.2 • a.1‖ := norm_add_le _ _
        _ ≤ (‖a.1 * b.1‖ + ‖a.2 • b.1‖) + ‖b.2 • a.1‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖a.1‖ * ‖b.1‖ + ‖a.2‖ * ‖b.1‖ + ‖b.2‖ * ‖a.1‖ := by
            rw [norm_smul, norm_smul]
            gcongr
            exact norm_mul_le a.1 b.1
    have h2 : ‖a.2 * b.2‖ = ‖a.2‖ * ‖b.2‖ := norm_mul a.2 b.2
    nlinarith
  · intro φ
    refine ⟨fun a => φ a.1 + a.2, ⟨hext φ, fun f => by simp⟩, ?_⟩
    rintro ψ ⟨⟨h1, hadd, hsmul, _⟩, hrest⟩
    funext ⟨f, c⟩
    have hdecomp : (f, c) = (f, 0) + c • (0, (1 : ℂ)) := by
      ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [hadd, hsmul, hrest f, h1, mul_one]
  · intro ⟨f, c⟩
    constructor
    · intro hall
      have h0 : c = 0 := by
        have h := hall (fun a : L × ℂ => (0 : L →ₙₐ[ℂ] ℂ) a.1 + a.2) (hext 0)
        simpa using h
      refine ⟨h0, fun φ => ?_⟩
      have h := hall (fun a : L × ℂ => φ a.1 + a.2) (hext φ)
      simpa [h0] using h
    · rintro ⟨hc, hφ⟩ ψ ⟨h1, hadd, hsmul, hmul⟩
      dsimp only at hc hφ
      subst hc
      let φ : L →ₙₐ[ℂ] ℂ :=
        { toFun := fun x => ψ (x, 0)
          map_smul' := fun z x => by
            have := hsmul z (x, 0)
            simpa [smul_eq_mul] using this
          map_zero' := by
            have h := hsmul 0 ((0 : L), (0 : ℂ))
            rw [zero_smul, zero_mul] at h
            exact h
          map_add' := fun x y => by
            have := hadd (x, 0) (y, 0)
            simpa using this
          map_mul' := fun x y => by
            have := hmul (x, 0) (y, 0)
            simpa [mulU] using this }
      exact hφ φ
