import OMAStatements.S_mo_416886

open OMA.S_mo_416886

theorem OMA.solution : type_of% @OMA.S_mo_416886.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ K V _
    let toFun : AssocBundle G K V → (G ⧸ K) × V :=
      Quotient.lift (fun p : G × V => (QuotientGroup.mk (s := K) p.1, p.1 • p.2))
        (by
          rintro ⟨g₁, v₁⟩ ⟨g₂, v₂⟩ ⟨k, hg, hv⟩
          dsimp only at hg hv
          apply Prod.ext
          · rw [← hg]
            symm
            exact QuotientGroup.eq.mpr (by simp [mul_assoc])
          · rw [← hg, ← hv, mul_smul, smul_inv_smul])
    let invFun : (G ⧸ K) × V → AssocBundle G K V := fun q =>
      Quotient.liftOn q.1 (fun g : G => Quotient.mk (assocSetoid G K V) (g, g⁻¹ • q.2))
        (by
          intro g₁ g₂ hrel
          have hmem : g₁⁻¹ * g₂ ∈ K := QuotientGroup.leftRel_apply.mp hrel
          apply Quotient.sound
          refine ⟨⟨g₁⁻¹ * g₂, hmem⟩, by simp, ?_⟩
          simp [mul_smul])
    refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h p =>
          change Quotient.mk (assocSetoid G K V) (p.1, p.1⁻¹ • (p.1 • p.2)) =
            Quotient.mk (assocSetoid G K V) p
          rw [inv_smul_smul]
      right_inv := fun ⟨q, v⟩ => by
        induction q using Quotient.inductionOn with
        | h g =>
          change (QuotientGroup.mk (s := K) g, g • (g⁻¹ • v)) = (QuotientGroup.mk (s := K) g, v)
          rw [smul_inv_smul] }, fun _ _ => rfl⟩
  · intro A _ _ g X Z₁ Z₂
    have h1 : HasDerivAt (fun t : ℝ => (1 : A) + t • Z₁) Z₁ 0 := by
      have h : HasDerivAt (fun t : ℝ => t • Z₁) Z₁ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const Z₁
      exact h.const_add (1 : A)
    have h2 : HasDerivAt (fun t : ℝ => X + t • Z₂) Z₂ 0 := by
      have h : HasDerivAt (fun t : ℝ => t • Z₂) Z₂ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const Z₂
      exact h.const_add X
    have h3 : HasDerivAt (fun t : ℝ => (1 : A) - t • Z₁) (-Z₁) 0 := by
      have h : HasDerivAt (fun t : ℝ => t • (-Z₁)) (-Z₁) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (-Z₁)
      have h' : HasDerivAt (fun t : ℝ => (1 : A) + t • (-Z₁)) (-Z₁) 0 := h.const_add (1 : A)
      simpa [smul_neg, sub_eq_add_neg] using h'
    have h12 : HasDerivAt (fun t : ℝ => ((1 : A) + t • Z₁) * (X + t • Z₂)) (Z₁ * X + Z₂) 0 := by
      have h := h1.mul h2
      simp only [zero_smul, add_zero, one_mul] at h
      exact h
    have h123 : HasDerivAt (fun t : ℝ => ((1 : A) + t • Z₁) * (X + t • Z₂) * ((1 : A) - t • Z₁))
        (Z₁ * X - X * Z₁ + Z₂) 0 := by
      have h := h12.mul h3
      simp only [zero_smul, add_zero, sub_zero, one_mul, mul_one, mul_neg] at h
      have heq : Z₁ * X - X * Z₁ + Z₂ = Z₁ * X + Z₂ + -(X * Z₁) := by abel
      rw [heq]
      exact h
    have hleft : HasDerivAt
        (fun t : ℝ => (g : A) * (((1 : A) + t • Z₁) * (X + t • Z₂) * ((1 : A) - t • Z₁)))
        ((g : A) * (Z₁ * X - X * Z₁ + Z₂)) 0 :=
      h123.const_mul (g : A)
    have hfull := hleft.mul_const ((g⁻¹ : Aˣ) : A)
    convert hfull using 1
    funext t
    simp only [mul_assoc]
  · intro 𝔤 _ _ 𝔨 Adg X
    let dpi : (𝔤 × 𝔤) →ₗ[ℝ] (𝔤 ⧸ 𝔨) × 𝔤 :=
      { toFun := fun p => (Submodule.Quotient.mk p.1, Adg (⁅p.1, X⁆ + p.2))
        map_add' := fun p q => by
          apply Prod.ext
          · rfl
          · change Adg (⁅p.1 + q.1, X⁆ + (p.2 + q.2)) = Adg (⁅p.1, X⁆ + p.2) + Adg (⁅q.1, X⁆ + q.2)
            rw [add_lie, ← map_add]
            congr 1
            abel
        map_smul' := fun r p => by
          apply Prod.ext
          · rfl
          · change Adg (⁅r • p.1, X⁆ + r • p.2) = r • Adg (⁅p.1, X⁆ + p.2)
            rw [smul_lie, ← smul_add, map_smul] }
    refine ⟨dpi, fun _ _ => rfl, ?_, ?_⟩
    · rintro ⟨q, w⟩
      obtain ⟨Z₁, rfl⟩ := Submodule.Quotient.mk_surjective 𝔨 q
      refine ⟨(Z₁, Adg.symm w - ⁅Z₁, X⁆), ?_⟩
      apply Prod.ext
      · rfl
      · change Adg (⁅Z₁, X⁆ + (Adg.symm w - ⁅Z₁, X⁆)) = w
        rw [add_sub_cancel, Adg.apply_symm_apply]
    · intro Z₁ Z₂
      constructor
      · intro h0
        have h1 : Submodule.Quotient.mk (p := 𝔨) Z₁ = 0 := congrArg Prod.fst h0
        have h2 : Adg (⁅Z₁, X⁆ + Z₂) = 0 := congrArg Prod.snd h0
        refine ⟨(Submodule.Quotient.mk_eq_zero 𝔨).mp h1, ?_⟩
        have h3 : ⁅Z₁, X⁆ + Z₂ = 0 := Adg.injective (by rw [h2, map_zero])
        exact eq_neg_of_add_eq_zero_right h3
      · rintro ⟨h1, rfl⟩
        apply Prod.ext
        · exact (Submodule.Quotient.mk_eq_zero 𝔨).mpr h1
        · change Adg (⁅Z₁, X⁆ + -⁅Z₁, X⁆) = 0
          rw [add_neg_cancel, map_zero]
