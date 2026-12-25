import OMAStatements.S_mo_434755

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_434755.main := by
  intro Sp _ St _ _ L R adj F _ H K DC DE _ _ d C E i hC hE hnat hsC_iso hsE_iso
  classical
  let sC : L.obj C ⟶ ∐ DC := (adj.homEquiv C (∐ DC)).symm hC
  let sE : L.obj E ⟶ ∐ DE := (adj.homEquiv E (∐ DE)).symm hE
  have hsC_eq : sC = L.map hC ≫ adj.counit.app (∐ DC) := rfl
  have hsE_eq : sE = L.map hE ≫ adj.counit.app (∐ DE) := rfl
  have hsq : sC ≫ Limits.Sigma.map d = L.map i ≫ sE := by
    have h1 := (adj.homEquiv_naturality_right_symm hC (Limits.Sigma.map d)).symm
    have h2 := (adj.homEquiv_naturality_left_symm i hE).symm
    exact h1.trans ((congrArg (adj.homEquiv C (∐ DE)).symm hnat).trans h2.symm)
  have hmap_iso_surj : ∀ {X Y : St} (f : X ⟶ Y) [IsIso f],
      Function.Surjective (H.map f.op).hom := by
    intro X Y f _ y
    refine ⟨(H.map (inv f).op).hom y, ?_⟩
    change ((H.map (inv f).op ≫ H.map f.op).hom) y = y
    rw [← H.map_comp, ← op_comp, IsIso.hom_inv_id, op_id, H.map_id]; rfl
  have hmap_iso_inj : ∀ {X Y : St} (f : X ⟶ Y) [IsIso f],
      Function.Injective (H.map f.op).hom := by
    intro X Y f _ x y hxy
    have h1 := congrArg (H.map (inv f).op).hom hxy
    have hcomp : ∀ z, (H.map (inv f).op).hom ((H.map f.op).hom z) = z := fun z => by
      change ((H.map f.op ≫ H.map (inv f).op).hom) z = z
      rw [← H.map_comp, ← op_comp, IsIso.inv_hom_id, op_id, H.map_id]; rfl
    simpa [hcomp] using h1
  have him_comp_apply : ∀ {X Y Z : St} (f : X ⟶ Y) (g : Y ⟶ Z) (z : H.obj (op Z)),
      (H.map (f ≫ g).op).hom z = (H.map f.op).hom ((H.map g.op).hom z) := by
    intro X Y Z f g z
    rw [op_comp, H.map_comp]; rfl
  have hpart1 : OMA.S_mo_434755.im H (L.map hE) = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨z, hz⟩ := hmap_iso_surj sE y
    refine ⟨(H.map (adj.counit.app (∐ DE)).op).hom z, ?_⟩
    rw [← him_comp_apply, ← hsE_eq, hz]
  have hpart2 : OMA.S_mo_434755.im H (L.map (i ≫ hE)) = OMA.S_mo_434755.im H (L.map i) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(H.map (L.map hE).op).hom z, by rw [L.map_comp, him_comp_apply]⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨w, hw⟩ := hmap_iso_surj sE z
      refine ⟨(H.map (adj.counit.app (∐ DE)).op).hom w, ?_⟩
      rw [L.map_comp, him_comp_apply, ← him_comp_apply (L.map hE), ← hsE_eq, hw]
  refine ⟨hpart1, hpart2, ?_⟩
  intro k x
  rw [hpart2]
  have hι_map : ∀ j, Limits.Sigma.ι DC j ≫ Limits.Sigma.map d = d j ≫ Limits.Sigma.ι DE j := fun j => by
    dsimp only [Limits.Sigma.map]
    exact Limits.colimit.ι_desc _ (Discrete.mk j)
  have hpi_nat : Limits.Sigma.map d ≫ Limits.Sigma.π DE k = Limits.Sigma.π DC k ≫ d k := by
    apply Limits.Sigma.hom_ext; intro j
    rw [← Category.assoc, hι_map, Category.assoc]
    by_cases hjk : j = k
    · subst hjk
      simp [Limits.Sigma.π]
    · simp [Limits.Sigma.π, hjk]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := hmap_iso_surj sE z
    have hEq : (H.map sC.op).hom ((H.map (Limits.Sigma.π DC k).op).hom x) =
        (H.map sC.op).hom ((H.map (Limits.Sigma.map d).op).hom w) := by
      rw [← him_comp_apply sC (Limits.Sigma.π DC k), ← him_comp_apply sC (Limits.Sigma.map d), hsq, him_comp_apply (L.map i) sE, hw]
      exact hz.symm
    have hπ_eq := hmap_iso_inj sC hEq
    have hι := congrArg (H.map (Limits.Sigma.ι DC k).op).hom hπ_eq
    have hιπ : Limits.Sigma.ι DC k ≫ Limits.Sigma.π DC k = 𝟙 _ := by simp [Limits.Sigma.π]
    rw [← him_comp_apply, hιπ, op_id, H.map_id] at hι
    change x = _ at hι
    rw [← him_comp_apply, hι_map, him_comp_apply] at hι
    exact ⟨(H.map (Limits.Sigma.ι DE k).op).hom w, hι.symm⟩
  · rintro ⟨y, rfl⟩
    let z : H.obj (op (L.obj E)) := (H.map (sE ≫ Limits.Sigma.π DE k).op).hom y
    refine ⟨z, ?_⟩
    dsimp only [z, OMA.S_mo_434755.ext]
    rw [← him_comp_apply, ← Category.assoc, ← hsq, Category.assoc, hpi_nat, ← Category.assoc]
    rw [him_comp_apply, him_comp_apply]
