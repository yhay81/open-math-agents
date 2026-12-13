import OMAStatements.S_mo_489966

open CategoryTheory OMA.S_mo_489966

namespace OMA_Helpers_mo_489966

private noncomputable def liftHom (G : ℕ → Type) [∀ n, Groupoid (G n)]
    (F : ∀ n, G (n + 1) ⥤ G n) (hfull : ∀ n, (F n).Full)
    (x y : TwoLimObj G F) (f0 : x.obj 0 ⟶ y.obj 0) : ∀ n, x.obj n ⟶ y.obj n
  | 0 => f0
  | n + 1 =>
    let fn := liftHom G F hfull x y f0 n
    let g : (F n).obj (x.obj (n + 1)) ⟶ (F n).obj (y.obj (n + 1)) :=
      (x.trans n).hom ≫ fn ≫ (y.trans n).inv
    ((hfull n).map_surjective g).choose

end OMA_Helpers_mo_489966

theorem OMA.solution : type_of% @OMA.S_mo_489966.main := by
  intro G _ F
  have hsurj : Function.Surjective (compare G F) := by
    rintro ⟨c, hc⟩
    let obj : ∀ n, G n := fun n => Quotient.out (c n)
    have hmk : ∀ n, Quotient.mk (isoSetoid (G n)) (obj n) = c n := fun n => Quotient.out_eq (c n)
    have htrans : ∀ n, Nonempty ((F n).obj (obj (n + 1)) ≅ obj n) := by
      intro n
      have h1 : Quotient.mk (isoSetoid (G n)) ((F n).obj (obj (n + 1))) =
          Quotient.mk (isoSetoid (G n)) (obj n) := by
        calc Quotient.mk (isoSetoid (G n)) ((F n).obj (obj (n + 1)))
            = pi0Map (F n) (Quotient.mk (isoSetoid (G (n + 1))) (obj (n + 1))) := rfl
          _ = pi0Map (F n) (c (n + 1)) := by rw [hmk (n + 1)]
          _ = c n := hc n
          _ = Quotient.mk (isoSetoid (G n)) (obj n) := (hmk n).symm
      exact Quotient.exact h1
    let x : TwoLimObj G F := ⟨obj, fun n => (htrans n).some⟩
    refine ⟨Quotient.mk (twoLimSetoid G F) x, ?_⟩
    apply Subtype.ext
    funext n
    exact hmk n
  refine ⟨hsurj, fun hfull => ⟨?_, hsurj⟩⟩
  intro q₁ q₂ heq
  induction q₁ using Quotient.ind with
  | _ x =>
    induction q₂ using Quotient.ind with
    | _ y =>
      have h0 : Nonempty (x.obj 0 ≅ y.obj 0) := by
        have hcomp : Quotient.mk (isoSetoid (G 0)) (x.obj 0) =
            Quotient.mk (isoSetoid (G 0)) (y.obj 0) :=
          congrFun (congrArg Subtype.val heq) 0
        exact Quotient.exact hcomp
      let f := OMA_Helpers_mo_489966.liftHom G F hfull x y h0.some.hom
      let isoAt : ∀ n, x.obj n ≅ y.obj n := fun n =>
        { hom := f n
          inv := Groupoid.inv (f n)
          hom_inv_id := Groupoid.comp_inv _
          inv_hom_id := Groupoid.inv_comp _ }
      have hcomm : ∀ n, (F n).map (isoAt (n + 1)).hom ≫ (y.trans n).hom =
          (x.trans n).hom ≫ (isoAt n).hom := by
        intro n
        have hspec : (F n).map (f (n + 1)) = (x.trans n).hom ≫ f n ≫ (y.trans n).inv :=
          ((hfull n).map_surjective ((x.trans n).hom ≫ f n ≫ (y.trans n).inv)).choose_spec
        change (F n).map (f (n + 1)) ≫ (y.trans n).hom = (x.trans n).hom ≫ f n
        rw [hspec]
        simp [Category.assoc]
      exact Quotient.sound ⟨⟨isoAt, hcomm⟩⟩
