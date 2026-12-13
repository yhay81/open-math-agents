import OMAStatements.S_mo_511573
import Mathlib.CategoryTheory.Presentable.CardinalDirectedPoset
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Disproof of MathOverflow 511573: `FreeAbᵒᵖ` is not accessible

Suppose `FreeAbᵒᵖ` is accessible. Then every object of `FreeAbᵒᵖ`, in particular `op ℤ`,
is `κ`-presentable for some regular cardinal `κ`. Let `X = κ.out` and `J = SetCardinalLT κ X`,
which is a small `κ`-filtered poset. Consider the diagram `D : J ⥤ FreeAbᵒᵖ` sending
`S ⊆ X` (`|S| < κ`) to `op ((X \ S) →₀ ℤ)` with transition maps induced by the inclusions
`X \ T ↪ X \ S` for `S ⊆ T`.

Because every element of `X →₀ ℤ` has finite support (of cardinality `< ℵ₀ ≤ κ`), the colimit
of `D` in `FreeAbᵒᵖ` is `op 0`. Applying `κ`-presentability of `op ℤ` to the two morphisms
`f₁, f₀ : op ℤ ⟶ D(∅)` given by `∑ c_x e_x ↦ ∑ c_x` and `0` forces `f₁` and `f₀` to agree
on `(X \ T) →₀ ℤ` for some `T` with `|T| < κ`. Since `|T| < κ = |X|`, there exists `x ∈ X \ T`,
and evaluating at `e_x` yields `1 = 0`.
-/

namespace OMA_P_mo_511573

noncomputable section

open CategoryTheory Limits CardinalDirectedPoset
open OMA.S_mo_511573

/-- The trivial free abelian group `Empty →₀ ℤ` in `FreeAb`. -/
def zeroObj : FreeAb :=
  ⟨AddCommGrpCat.of (Empty →₀ ℤ), inferInstance⟩

/-- `ℤ` as an object of `FreeAb`. -/
def zObj : FreeAb :=
  ⟨AddCommGrpCat.of ℤ, inferInstance⟩

instance : Subsingleton zeroObj.obj := by
  dsimp [zeroObj]
  infer_instance

/-- The diagram `D : SetCardinalLT κ X ⥤ FreeAbᵒᵖ` sending `S` to `op ({x : X // x ∉ S.1} →₀ ℤ)`. -/
def freeDiag (κ : Cardinal.{0}) [Fact κ.IsRegular] (X : Type 0) :
    SetCardinalLT κ X ⥤ FreeAbᵒᵖ where
  obj S := Opposite.op ⟨AddCommGrpCat.of ({x : X // x ∉ S.1} →₀ ℤ), inferInstance⟩
  map {S T} h :=
    let incl : {x : X // x ∉ T.1} → {x : X // x ∉ S.1} :=
      fun y => ⟨y.1, fun hs => y.2 (leOfHom h hs)⟩
    (ObjectProperty.homMk (AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom incl))).op
  map_id S := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro f
    change Finsupp.mapDomain id f = f
    exact Finsupp.mapDomain_id
  map_comp {S T U} h1 h2 := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro f
    change Finsupp.mapDomain _ f = Finsupp.mapDomain _ (Finsupp.mapDomain _ f)
    rw [← Finsupp.mapDomain_comp]
    rfl

/-- The empty set as an element of `SetCardinalLT κ X`. -/
def emptyS (κ : Cardinal.{0}) [Fact κ.IsRegular] (X : Type 0) : SetCardinalLT κ X :=
  ⟨∅, hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)⟩

/-- The cocone over `freeDiag κ X` with point `op zeroObj`. -/
def zeroCocone (κ : Cardinal.{0}) [Fact κ.IsRegular] (X : Type 0) :
    Cocone (freeDiag κ X) where
  pt := Opposite.op zeroObj
  ι := {
    app := fun S => (ObjectProperty.homMk (0 : zeroObj.obj ⟶ (freeDiag κ X).obj S |>.unop.obj)).op
    naturality := fun {S T} h => by
      apply Quiver.Hom.unop_inj
      apply ObjectProperty.hom_ext
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      have hx : x = 0 := Subsingleton.elim (α := zeroObj.obj) x 0
      subst hx
      simp
  }

/-- `zeroCocone κ X` is a colimit cocone of `freeDiag κ X` in `FreeAbᵒᵖ`. -/
def isColimitZeroCocone (κ : Cardinal.{0}) [Fact κ.IsRegular] (X : Type 0) :
    IsColimit (zeroCocone κ X) where
  desc s := (ObjectProperty.homMk (0 : s.pt.unop.obj ⟶ zeroObj.obj)).op
  fac s S := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    ext a
    change (0 : s.pt.unop.obj →+ ((freeDiag κ X).obj S).unop.obj) a =
      ((s.ι.app S).unop.hom.hom) a
    rw [AddMonoidHom.zero_apply]
    symm
    -- First show the component at `emptyS` vanishes on `a`.
    let S0 := emptyS κ X
    let x : {u : X // u ∉ S0.1} →₀ ℤ := ((s.ι.app S0).unop.hom.hom) a
    have hx0 : x = 0 := by
      let F : Set X := Subtype.val '' (x.support : Set {u : X // u ∉ S0.1})
      have hFfin : F.Finite := (x.support.finite_toSet).image Subtype.val
      let T : SetCardinalLT κ X :=
        ⟨F, hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)⟩
      have hle : S0 ≤ T := Set.empty_subset F
      have hw := s.w (homOfLE hle)
      have hw' : ((freeDiag κ X).map (homOfLE hle)).unop.hom.hom (((s.ι.app T).unop.hom.hom) a) = x := by
        have := congrArg (fun t : (freeDiag κ X).obj S0 ⟶ s.pt => (t.unop.hom.hom) a) hw
        exact this
      ext y
      by_contra hne
      have hy_supp : y ∈ x.support := Finsupp.mem_support_iff.mpr hne
      have hyF : y.1 ∈ T.1 := ⟨y, hy_supp, rfl⟩
      rw [← hw'] at hne
      apply hne
      change Finsupp.mapDomain (fun z : {u : X // u ∉ T.1} => (⟨z.1, Set.notMem_empty z.1⟩ : {u : X // u ∉ S0.1}))
        (((s.ι.app T).unop.hom.hom) a) y = 0
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨z, hz⟩
      have : z.1 = y.1 := congrArg Subtype.val hz
      exact z.2 (this.symm ▸ hyF)
    -- Now deduce the component at any `S` vanishes by injectivity of `mapDomain`.
    have hleS : S0 ≤ S := Set.empty_subset S.1
    have hwS := s.w (homOfLE hleS)
    have hwS' : ((freeDiag κ X).map (homOfLE hleS)).unop.hom.hom (((s.ι.app S).unop.hom.hom) a) = x := by
      have := congrArg (fun t : (freeDiag κ X).obj S0 ⟶ s.pt => (t.unop.hom.hom) a) hwS
      exact this
    let inclS : {u : X // u ∉ S.1} → {u : X // u ∉ S0.1} :=
      fun z => ⟨z.1, Set.notMem_empty z.1⟩
    have hinj : Function.Injective inclS := by
      intro z1 z2 h
      exact Subtype.ext (congrArg (Subtype.val : {u : X // u ∉ S0.1} → X) h)
    let y : {u : X // u ∉ S.1} →₀ ℤ := ((s.ι.app S).unop.hom.hom) a
    change y = 0
    apply Finsupp.mapDomain_injective hinj
    rw [Finsupp.mapDomain_zero]
    exact hwS'.trans hx0
  uniq s m _ := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    exact Subsingleton.elim (α := zeroObj.obj) _ _

end

end OMA_P_mo_511573

open CategoryTheory Limits CardinalDirectedPoset OMA.S_mo_511573 OMA_P_mo_511573 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511573.main) := by
  intro hacc
  have : IsAccessibleCategory.{0} FreeAbᵒᵖ := hacc
  have : IsPresentable.{0} (Opposite.op zObj) := inferInstance
  obtain ⟨κ, hκ, hpres⟩ :=
    Functor.IsAccessible.exists_cardinal (F := coyoneda.obj (Opposite.op (Opposite.op zObj)))
  have : IsCardinalPresentable (Opposite.op zObj) κ := hpres
  let X : Type 0 := κ.out
  let S0 := emptyS κ X
  let sumHom : ({u : X // u ∉ S0.1} →₀ ℤ) →+ ℤ :=
    Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)
  let f1 : Opposite.op zObj ⟶ (freeDiag κ X).obj S0 :=
    (ObjectProperty.homMk (AddCommGrpCat.ofHom sumHom)).op
  let f0 : Opposite.op zObj ⟶ (freeDiag κ X).obj S0 :=
    (ObjectProperty.homMk (0 : ((freeDiag κ X).obj S0).unop.obj ⟶ zObj.obj)).op
  have hf : f1 ≫ (zeroCocone κ X).ι.app S0 = f0 ≫ (zeroCocone κ X).ι.app S0 := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    have ha : a = 0 := Subsingleton.elim (α := zeroObj.obj) a 0
    subst ha
    simp
  obtain ⟨T, u, hu⟩ :=
    IsCardinalPresentable.exists_eq_of_isColimit' κ (isColimitZeroCocone κ X) f1 f0 hf
  have hne : ∃ x : X, x ∉ T.1 := by
    by_contra hall
    push Not at hall
    have hTuniv : T.1 = Set.univ := Set.eq_univ_of_forall hall
    have hlt : Cardinal.mk T.1 < κ := (hasCardinalLT_iff_cardinal_mk_lt T.1 κ).mp T.2
    rw [hTuniv, Cardinal.mk_univ, Cardinal.mk_out] at hlt
    exact lt_irrefl κ hlt
  obtain ⟨x, hx⟩ := hne
  let e : {u : X // u ∉ T.1} →₀ ℤ := Finsupp.single ⟨x, hx⟩ 1
  have heq := congrArg (fun t : Opposite.op zObj ⟶ (freeDiag κ X).obj T => (t.unop.hom.hom) e) hu
  have h1 : ((f1 ≫ (freeDiag κ X).map u).unop.hom.hom) e = (1 : ℤ) := by
    change sumHom (Finsupp.mapDomain (fun z : {u : X // u ∉ T.1} => (⟨z.1, Set.notMem_empty z.1⟩ : {u : X // u ∉ S0.1})) e) = 1
    simp [e, sumHom, Finsupp.mapDomain_single]
  have h0 : ((f0 ≫ (freeDiag κ X).map u).unop.hom.hom) e = (0 : ℤ) := rfl
  exact Int.one_ne_zero (h1.symm.trans (heq.trans h0))
