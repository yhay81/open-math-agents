import OMAStatements.S_mo_297624

namespace MO297624Proof

open CategoryTheory OMA.S_mo_297624

private def evalAt {A : AddCommGrpCat.{0}} (a : A) : AddCommGrpCat.of ℤ ⟶ A :=
  AddCommGrpCat.ofHom
    { toFun := fun n => n • a
      map_zero' := zero_zsmul a
      map_add' := fun m n => add_zsmul a m n }

private lemma evalAt_one {A : AddCommGrpCat.{0}} (a : A) :
    (evalAt a).hom (1 : ℤ) = a :=
  one_zsmul a

private lemma int_hom_ext {A : AddCommGrpCat.{0}} {f g : AddCommGrpCat.of ℤ ⟶ A}
    (h : f.hom (1 : ℤ) = g.hom (1 : ℤ)) : f = g := by
  ext
  exact h

private lemma evalAt_comp {A B : AddCommGrpCat.{0}} (a : A) (f : A ⟶ B) :
    evalAt a ≫ f = evalAt (f.hom a) := by
  apply int_hom_ext
  change f.hom ((evalAt a).hom (1 : ℤ)) = (evalAt (f.hom a)).hom (1 : ℤ)
  rw [evalAt_one, evalAt_one]

private def Zobj : singletonInt.FullSubcategory :=
  ⟨AddCommGrpCat.of ℤ, rfl⟩

private lemma singletonInt_faithful : (restrictedYoneda singletonInt).Faithful := by
  constructor
  intro A B f g hfg
  ext a
  have happ : ((restrictedYoneda singletonInt).map f).app (Opposite.op Zobj) (evalAt a) =
      ((restrictedYoneda singletonInt).map g).app (Opposite.op Zobj) (evalAt a) :=
    congrArg (fun τ => (τ.app (Opposite.op Zobj)) (evalAt a)) hfg
  have h1 := congrArg (fun (u : AddCommGrpCat.of ℤ ⟶ B) => u.hom (1 : ℤ)) happ
  change f.hom ((evalAt a).hom (1 : ℤ)) = g.hom ((evalAt a).hom (1 : ℤ)) at h1
  rw [evalAt_one] at h1
  exact h1

private lemma singletonInt_reflectsIso :
    (restrictedYoneda singletonInt).ReflectsIsomorphisms := by
  constructor
  intro A B f hf
  let e : ((restrictedYoneda singletonInt).obj A).obj (Opposite.op Zobj) ≅
      ((restrictedYoneda singletonInt).obj B).obj (Opposite.op Zobj) :=
    (asIso ((restrictedYoneda singletonInt).map f)).app (Opposite.op Zobj)
  let invMap : (AddCommGrpCat.of ℤ ⟶ B) → (AddCommGrpCat.of ℤ ⟶ A) :=
    fun v => e.inv v
  let gFun : B → A := fun b => (invMap (evalAt b)).hom (1 : ℤ)
  have hfg : ∀ b : B, f.hom (gFun b) = b := by
    intro b
    have hcomp : e.hom (e.inv (evalAt b)) = evalAt b :=
      ConcreteCategory.congr_hom e.inv_hom_id (evalAt b)
    have h1 := congrArg (fun (u : AddCommGrpCat.of ℤ ⟶ B) => u.hom (1 : ℤ)) hcomp
    change f.hom (gFun b) = (evalAt b).hom (1 : ℤ) at h1
    rw [evalAt_one] at h1
    exact h1
  have hgf : ∀ a : A, gFun (f.hom a) = a := by
    intro a
    have hcomp : e.inv (e.hom (evalAt a)) = evalAt a :=
      ConcreteCategory.congr_hom e.hom_inv_id (evalAt a)
    have hhom : e.hom (evalAt a) = evalAt (f.hom a) := evalAt_comp a f
    rw [hhom] at hcomp
    have h1 := congrArg (fun (u : AddCommGrpCat.of ℤ ⟶ A) => u.hom (1 : ℤ)) hcomp
    change gFun (f.hom a) = (evalAt a).hom (1 : ℤ) at h1
    rw [evalAt_one] at h1
    exact h1
  have hf_inj : Function.Injective f.hom := by
    intro a₁ a₂ h
    have := congrArg gFun h
    rwa [hgf, hgf] at this
  let g : B ⟶ A := AddCommGrpCat.ofHom
    { toFun := gFun
      map_zero' := hf_inj (by rw [hfg, map_zero])
      map_add' := fun b₁ b₂ => hf_inj (by rw [hfg, map_add, hfg, hfg]) }
  refine ⟨⟨g, ?_, ?_⟩⟩
  · ext a
    exact hgf a
  · ext b
    exact hfg b

private def nonAdditiveFun (p : ℤ × ℤ) : ℤ :=
  if p.1 = 0 then p.2 else p.1

private lemma nonAdditiveFun_smul (n : ℤ) (p : ℤ × ℤ) :
    nonAdditiveFun (n • p) = n * nonAdditiveFun p := by
  rcases p with ⟨x, y⟩
  change (if n * x = 0 then n * y else n * x) = n * (if x = 0 then y else x)
  by_cases hn : n = 0
  · simp [hn]
  · by_cases hx : x = 0
    · simp [hx]
    · have hnx : n * x ≠ 0 := mul_ne_zero hn hx
      simp [hx, hnx]

private lemma singletonInt_not_dense : ¬ IsDenseGenerator singletonInt := by
  intro ⟨hFull, _⟩
  let A : AddCommGrpCat.{0} := AddCommGrpCat.of (ℤ × ℤ)
  let B : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
  let eOf : ∀ X : singletonInt.FullSubcategory, X.obj ≅ AddCommGrpCat.of ℤ :=
    fun X => eqToIso X.property
  let ηFun : ∀ (X : singletonInt.FullSubcategoryᵒᵖ),
      ((restrictedYoneda singletonInt).obj A).obj X →
      ((restrictedYoneda singletonInt).obj B).obj X :=
    fun X u =>
      let uA : X.unop.obj ⟶ A := u
      let p : ℤ × ℤ := ((eOf X.unop).inv ≫ uA).hom (1 : ℤ)
      (eOf X.unop).hom ≫ evalAt (A := B) (nonAdditiveFun p)
  let η : (restrictedYoneda singletonInt).obj A ⟶ (restrictedYoneda singletonInt).obj B :=
    { app := fun X => TypeCat.ofHom (ηFun X)
      naturality := by
        intro X Y m
        ext u
        let uA : X.unop.obj ⟶ A := u
        let m' : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
          (eOf Y.unop).inv ≫ m.unop.hom ≫ (eOf X.unop).hom
        let n : ℤ := m'.hom (1 : ℤ)
        have hcomp_eq : (eOf Y.unop).inv ≫ m.unop.hom ≫ uA =
            m' ≫ ((eOf X.unop).inv ≫ uA) := by
          simp only [m', Category.assoc, Iso.hom_inv_id_assoc]
        have heval_l : ((eOf Y.unop).inv ≫ m.unop.hom ≫ uA).hom (1 : ℤ) =
            n • (((eOf X.unop).inv ≫ uA).hom (1 : ℤ)) := by
          rw [hcomp_eq]
          change ((eOf X.unop).inv ≫ uA).hom n = n • (((eOf X.unop).inv ≫ uA).hom (1 : ℤ))
          have := map_zsmul ((eOf X.unop).inv ≫ uA).hom n (1 : ℤ)
          simpa only [smul_eq_mul, mul_one] using this
        change (eOf Y.unop).hom ≫
            evalAt (A := B) (nonAdditiveFun (((eOf Y.unop).inv ≫ m.unop.hom ≫ uA).hom (1 : ℤ))) =
            m.unop.hom ≫ (eOf X.unop).hom ≫
            evalAt (A := B) (nonAdditiveFun (((eOf X.unop).inv ≫ uA).hom (1 : ℤ)))
        symm
        rw [← Iso.inv_comp_eq]
        apply int_hom_ext
        have h1 : ((eOf Y.unop).inv ≫ m.unop.hom ≫ (eOf X.unop).hom ≫
            evalAt (A := B) (nonAdditiveFun (((eOf X.unop).inv ≫ uA).hom (1 : ℤ)))).hom (1 : ℤ) =
            n * nonAdditiveFun (((eOf X.unop).inv ≫ uA).hom (1 : ℤ)) := by
          have hassoc : (eOf Y.unop).inv ≫ m.unop.hom ≫ (eOf X.unop).hom ≫
              evalAt (A := B) (nonAdditiveFun (((eOf X.unop).inv ≫ uA).hom (1 : ℤ))) =
              m' ≫ evalAt (A := B) (nonAdditiveFun (((eOf X.unop).inv ≫ uA).hom (1 : ℤ))) := by
            simp only [m', Category.assoc]
          rw [hassoc]
          change n • nonAdditiveFun (((eOf X.unop).inv ≫ uA).hom (1 : ℤ)) = _
          exact smul_eq_mul n _
        rw [h1, evalAt_one, heval_l, nonAdditiveFun_smul] }
  have : (restrictedYoneda singletonInt).Full := hFull
  let f : A ⟶ B := (restrictedYoneda singletonInt).preimage η
  have hf : (restrictedYoneda singletonInt).map f = η :=
    (restrictedYoneda singletonInt).map_preimage η
  have happ : ∀ p : ℤ × ℤ, f.hom p = nonAdditiveFun p := by
    intro p
    have h := congrArg (fun τ => (τ.app (Opposite.op Zobj)) (evalAt (A := A) p)) hf
    have h1 := congrArg (fun (v : AddCommGrpCat.of ℤ ⟶ B) => v.hom (1 : ℤ)) h
    change f.hom ((evalAt (A := A) p).hom (1 : ℤ)) =
      (𝟙 (AddCommGrpCat.of ℤ) ≫ evalAt (A := B)
        (nonAdditiveFun ((𝟙 (AddCommGrpCat.of ℤ) ≫ evalAt (A := A) p).hom (1 : ℤ)))).hom (1 : ℤ) at h1
    rw [Category.id_comp, Category.id_comp, evalAt_one, evalAt_one] at h1
    exact h1
  have h10 : f.hom (1, 0) = 1 := by rw [happ]; rfl
  have h01 : f.hom (0, 1) = 1 := by rw [happ]; rfl
  have h11 : f.hom (1, 1) = 1 := by rw [happ]; rfl
  have hadd : f.hom ((1, 0) + (0, 1)) = f.hom (1, 0) + f.hom (0, 1) :=
    map_add f.hom (1, 0) (0, 1)
  have hpair : ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (1 : ℤ)) := by decide
  rw [hpair, h11, h10, h01] at hadd
  change (1 : ℤ) = 1 + 1 at hadd
  omega

private theorem main_proof :
    (∀ (C : Type 1) [Category.{0} C] (P : ObjectProperty C),
      (IsDenseGenerator P → IsStrongGenerator P) ∧
      (IsStrongGenerator P → IsGenerator P)) ∧
    IsStrongGenerator singletonInt ∧
    ¬ IsDenseGenerator singletonInt := by
  refine ⟨?_, ⟨singletonInt_faithful, singletonInt_reflectsIso⟩, singletonInt_not_dense⟩
  intro C _ P
  constructor
  · intro ⟨hFull, hFaith⟩
    have := hFull
    have := hFaith
    exact ⟨hFaith, inferInstance⟩
  · intro h
    exact h.1

end MO297624Proof

theorem OMA.solution : type_of% @OMA.S_mo_297624.main := MO297624Proof.main_proof
