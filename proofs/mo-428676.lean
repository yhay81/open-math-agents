import OMAStatements.S_mo_428676

open CategoryTheory OMA.S_mo_428676

private def autEquivStab (G X : Type) [Group G] [MulAction G X] (x : X) :
    Aut (ActionGroupoid.mk (G := G) x) ≃* MulAction.stabilizer G x where
  toFun e := ⟨e.hom.1, e.hom.2⟩
  invFun s :=
    { hom := ⟨s.1, s.2⟩
      inv := ⟨s.1⁻¹, by
        have hs : s.1 • x = x := s.2
        calc s.1⁻¹ • x = s.1⁻¹ • (s.1 • x) := by rw [hs]
          _ = x := inv_smul_smul s.1 x⟩
      hom_inv_id := Subtype.ext (inv_mul_cancel s.1)
      inv_hom_id := Subtype.ext (mul_inv_cancel s.1) }
  left_inv e := Iso.ext (Subtype.ext rfl)
  right_inv s := Subtype.ext rfl
  map_mul' e₁ e₂ := Subtype.ext rfl

theorem OMA.solution : type_of% @OMA.S_mo_428676.main := by
  intro G X _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact ⟨autEquivStab G X x⟩
  · constructor
    · intro hsub g x hgx
      let e := (autEquivStab G X x).symm ⟨g, hgx⟩
      have he : e = 1 := Subsingleton.elim e 1
      have hs : (autEquivStab G X x) e = (autEquivStab G X x) 1 := congrArg _ he
      rw [MulEquiv.apply_symm_apply, map_one] at hs
      exact congrArg Subtype.val hs
    · intro hfree x
      refine ⟨fun e₁ e₂ => ?_⟩
      apply (autEquivStab G X x).injective
      ext
      have h1 : (autEquivStab G X x e₁).1 = 1 := hfree _ x (autEquivStab G X x e₁).2
      have h2 : (autEquivStab G X x e₂).1 = 1 := hfree _ x (autEquivStab G X x e₂).2
      exact h1.trans h2.symm
  · intro hfree
    classical
    let Q := MulAction.orbitRel.Quotient G X
    let F : ActionGroupoid G X ⥤ Discrete Q :=
      { obj := fun x => Discrete.mk (Quotient.mk'' x.obj)
        map := fun {x y} f =>
          Discrete.eqToHom (Quotient.sound' ⟨f.1⁻¹, by
            calc f.1⁻¹ • y.obj = f.1⁻¹ • (f.1 • x.obj) := by rw [f.2]
              _ = x.obj := inv_smul_smul f.1 x.obj⟩)
        map_id := fun x => by simp
        map_comp := fun f g => by simp }
    let Gfun : Discrete Q ⥤ ActionGroupoid G X :=
      { obj := fun q => ActionGroupoid.mk (Quotient.out q.as)
        map := fun {q₁ q₂} h =>
          eqToHom (by cases q₁; cases q₂; cases Discrete.ext (Discrete.eq_of_hom h); rfl)
        map_id := fun q => by simp
        map_comp := fun {q₁ q₂ q₃} f g => by
          cases q₁; cases q₂; cases q₃
          have hf := Discrete.eq_of_hom f
          have hg := Discrete.eq_of_hom g
          subst hf; subst hg
          simp }
    have huniq : ∀ {x y : ActionGroupoid G X} (f₁ f₂ : x ⟶ y), f₁ = f₂ := by
      intro x y f₁ f₂
      apply Subtype.ext
      have h : (f₁.1⁻¹ * f₂.1) • x.obj = x.obj := by
        calc (f₁.1⁻¹ * f₂.1) • x.obj = f₁.1⁻¹ • (f₂.1 • x.obj) := mul_smul _ _ _
          _ = f₁.1⁻¹ • (f₁.1 • x.obj) := by rw [f₂.2, f₁.2]
          _ = x.obj := inv_smul_smul _ _
      have h1 : f₁.1⁻¹ * f₂.1 = 1 := hfree _ x.obj h
      exact eq_of_inv_mul_eq_one h1
    let unitIso : 𝟭 (ActionGroupoid G X) ≅ F ⋙ Gfun :=
      NatIso.ofComponents
        (fun x =>
          have hrel : MulAction.orbitRel G X x.obj (Quotient.out (Quotient.mk'' x.obj)) :=
            Quotient.exact' (Quotient.out_eq (Quotient.mk'' x.obj)).symm
          let g := Classical.choose hrel
          have hg : g • Quotient.out (Quotient.mk'' x.obj) = x.obj := Classical.choose_spec hrel
          { hom := ⟨g⁻¹, by
              change g⁻¹ • x.obj = Quotient.out (Quotient.mk'' x.obj)
              calc g⁻¹ • x.obj = g⁻¹ • (g • Quotient.out (Quotient.mk'' x.obj)) := by rw [hg]
                _ = Quotient.out (Quotient.mk'' x.obj) := inv_smul_smul _ _⟩
            inv := ⟨g, hg⟩
            hom_inv_id := huniq _ _
            inv_hom_id := huniq _ _ })
        (fun _ => huniq _ _)
    let counitIso : Gfun ⋙ F ≅ 𝟭 (Discrete Q) :=
      NatIso.ofComponents
        (fun q => Discrete.eqToIso (Quotient.out_eq q.as))
        (fun _ => Subsingleton.elim _ _)
    exact ⟨CategoryTheory.Equivalence.mk F Gfun unitIso counitIso⟩
