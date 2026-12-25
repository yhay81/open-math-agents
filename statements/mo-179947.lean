import Mathlib

/-!
# Co-H-Spaces, Wedge Sums, and Reduced Suspensions

Source: https://mathoverflow.net/questions/179947

MathOverflow question 179947 asks for examples of co-H-spaces that are not
suspensions and do not admit a finite cone decomposition with respect to
finite-type wedges of spheres; Comment 1 notes forming wedge sums
`X ∨ Σ K(ℤ, N)` of a finite non-suspension co-H-space with a suspension.

This statement formalizes the foundational pointed-space theory of co-H-spaces
in `Type u`:
1. Pointed topological spaces `PtSpace`, continuous pointed maps `PtMap`,
   pointed homotopy `PtHomotopic`, wedge sums `wedge X Y` (with universal
   property `PtMap (wedge X Y) Z ≃ PtMap X Z × PtMap Y Z` and pinch projections
   `wedgeProjL`, `wedgeProjR`), and co-H-spaces (`IsCoHSpace X`: a pointed
   comultiplication `μ : PtMap X (wedge X X)` whose two fold projections are
   pointed homotopic to `id_X`).
2. Reduced suspension `redSusp X` (quotient of `I × X` collapsing
   `({0, 1} × X) ∪ (I × {x₀})` to the basepoint) carries a canonical co-H-space
   structure via the explicit pinch map sending `t ≤ 1/2` to `inl (2t, x)` and
   `t ≥ 1/2` to `inr (2t - 1, x)`.
3. Closure of co-H-spaces under wedge sums: if `X` and `Y` are co-H-spaces,
   then `wedge X Y` is a co-H-space (modeling `X ∨ Σ K(ℤ, N)` from Comment 1).
4. Invariance under pointed homotopy equivalence: if `X` and `Y` are pointed
   homotopy equivalent and `X` is a co-H-space, then `Y` is a co-H-space.

What is not stated: the existence of a co-H-space that is not a suspension and
admits no finite spherical cone decomposition, or Eilenberg-MacLane spaces
`K(ℤ, N)`.

Credit: @yhay81
-/

namespace OMA.S_mo_179947

universe u

/-- A pointed topological space in `Type u`. -/
structure PtSpace where
  carrier : Type u
  top : TopologicalSpace carrier
  pt : carrier

/-- A continuous basepoint-preserving map between pointed spaces. -/
structure PtMap (X Y : PtSpace.{u}) where
  toFun : X.carrier → Y.carrier
  cont : @Continuous X.carrier Y.carrier X.top Y.top toFun
  map_pt : toFun X.pt = Y.pt

/-- Identity pointed map. -/
def idPt (X : PtSpace.{u}) : PtMap X X :=
  ⟨id, @continuous_id X.carrier X.top, rfl⟩

/-- Composition of pointed maps. -/
def compPt {X Y Z : PtSpace.{u}} (g : PtMap Y Z) (f : PtMap X Y) : PtMap X Z :=
  ⟨g.toFun ∘ f.toFun, by
    let : TopologicalSpace X.carrier := X.top
    let : TopologicalSpace Y.carrier := Y.top
    let : TopologicalSpace Z.carrier := Z.top
    exact g.cont.comp f.cont,
    by change g.toFun (f.toFun X.pt) = Z.pt; rw [f.map_pt, g.map_pt]⟩

/-- Constant pointed map to the basepoint. -/
def constPt (X Y : PtSpace.{u}) : PtMap X Y :=
  ⟨fun _ => Y.pt, @continuous_const _ _ X.top Y.top _, rfl⟩

/-- Pointed homotopy between continuous pointed maps. -/
def PtHomotopic {X Y : PtSpace.{u}} (f g : PtMap X Y) : Prop :=
  ∃ H : unitInterval × X.carrier → Y.carrier,
    @Continuous _ _ (@instTopologicalSpaceProd _ _ _ X.top) Y.top H ∧
    (∀ x, H (0, x) = f.toFun x) ∧
    (∀ x, H (1, x) = g.toFun x) ∧
    (∀ t, H (t, X.pt) = Y.pt)

/-- Pointed homotopy equivalence between pointed spaces. -/
def PtHomotopyEquiv (X Y : PtSpace.{u}) : Prop :=
  ∃ (f : PtMap X Y) (g : PtMap Y X),
    PtHomotopic (compPt g f) (idPt X) ∧ PtHomotopic (compPt f g) (idPt Y)

/-- Equivalence relation collapsing the two basepoints of `X ⊕ Y`. -/
def wedgeSetoid (X Y : PtSpace.{u}) : Setoid (X.carrier ⊕ Y.carrier) where
  r a b := a = b ∨ (a = Sum.inl X.pt ∧ b = Sum.inr Y.pt) ∨ (a = Sum.inr Y.pt ∧ b = Sum.inl X.pt)
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    trans := by
      rintro a b c (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h1, rfl⟩)
      · exact Or.inr (Or.inr ⟨h1, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases h1
      · cases h1; exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · cases h1; exact Or.inl rfl
      · cases h1 }

/-- Wedge sum `X ∨ Y` with the quotient topology. -/
def wedge (X Y : PtSpace.{u}) : PtSpace.{u} where
  carrier := Quotient (wedgeSetoid X Y)
  top := @instTopologicalSpaceQuotient _ (wedgeSetoid X Y) (@instTopologicalSpaceSum _ _ X.top Y.top)
  pt := Quotient.mk (wedgeSetoid X Y) (Sum.inl X.pt)

/-- Left inclusion `X → X ∨ Y`. -/
def wedgeInl (X Y : PtSpace.{u}) : PtMap X (wedge X Y) :=
  ⟨fun x => Quotient.mk (wedgeSetoid X Y) (Sum.inl x),
    by
      letI : TopologicalSpace X.carrier := X.top
      letI : TopologicalSpace Y.carrier := Y.top
      exact continuous_quotient_mk'.comp continuous_inl,
    rfl⟩

/-- Right inclusion `Y → X ∨ Y`. -/
def wedgeInr (X Y : PtSpace.{u}) : PtMap Y (wedge X Y) :=
  ⟨fun y => Quotient.mk (wedgeSetoid X Y) (Sum.inr y),
    by
      letI : TopologicalSpace X.carrier := X.top
      letI : TopologicalSpace Y.carrier := Y.top
      exact continuous_quotient_mk'.comp continuous_inr,
    Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

/-- Copairing `X ∨ Y → Z` from pointed maps `f : X → Z` and `g : Y → Z`. -/
def wedgeLift {X Y Z : PtSpace.{u}} (f : PtMap X Z) (g : PtMap Y Z) : PtMap (wedge X Y) Z where
  toFun := Quotient.lift (Sum.elim f.toFun g.toFun) (by
    rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact f.map_pt.trans g.map_pt.symm
    · exact g.map_pt.trans f.map_pt.symm)
  cont := by
    letI : TopologicalSpace X.carrier := X.top
    letI : TopologicalSpace Y.carrier := Y.top
    letI : TopologicalSpace Z.carrier := Z.top
    exact continuous_quot_lift _ (f.cont.sumElim g.cont)
  map_pt := f.map_pt

/-- Left projection `X ∨ Y → X`. -/
def wedgeProjL (X Y : PtSpace.{u}) : PtMap (wedge X Y) X :=
  wedgeLift (idPt X) (constPt Y X)

/-- Right projection `X ∨ Y → Y`. -/
def wedgeProjR (X Y : PtSpace.{u}) : PtMap (wedge X Y) Y :=
  wedgeLift (constPt X Y) (idPt Y)

/-- A pointed space `X` is a co-H-space if it admits a pointed comultiplication `X → X ∨ X` whose two projections are pointed homotopic to `id_X`. -/
def IsCoHSpace (X : PtSpace.{u}) : Prop :=
  ∃ μ : PtMap X (wedge X X),
    PtHomotopic (compPt (wedgeProjL X X) μ) (idPt X) ∧
    PtHomotopic (compPt (wedgeProjR X X) μ) (idPt X)

/-- Degenerate locus `({0, 1} × X) ∪ (I × {x₀})` collapsed to form the reduced suspension `ΣX`. -/
def isSuspBase (X : PtSpace.{u}) (p : unitInterval × X.carrier) : Prop :=
  p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.pt

/-- Equivalence relation defining the reduced suspension `ΣX`. -/
def suspSetoid (X : PtSpace.{u}) : Setoid (unitInterval × X.carrier) where
  r p q := p = q ∨ (isSuspBase X p ∧ isSuspBase X q)
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by rintro p q (rfl | ⟨h1, h2⟩); exact Or.inl rfl; exact Or.inr ⟨h2, h1⟩
    trans := by
      rintro p q r (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h3, h4⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h4⟩ }

/-- Reduced suspension `ΣX` with the quotient topology. -/
def redSusp (X : PtSpace.{u}) : PtSpace.{u} where
  carrier := Quotient (suspSetoid X)
  top := @instTopologicalSpaceQuotient _ (suspSetoid X) (@instTopologicalSpaceProd _ _ _ X.top)
  pt := Quotient.mk (suspSetoid X) (0, X.pt)

theorem main : (∀ (X Y Z : PtSpace.{u}), Nonempty (PtMap (wedge X Y) Z ≃ (PtMap X Z × PtMap Y Z))) ∧ (∀ (X : PtSpace.{u}), IsCoHSpace (redSusp X)) ∧ (∀ (X Y : PtSpace.{u}), IsCoHSpace X → IsCoHSpace Y → IsCoHSpace (wedge X Y)) ∧ (∀ (X Y : PtSpace.{u}), PtHomotopyEquiv X Y → IsCoHSpace X → IsCoHSpace Y) := by sorry

end OMA.S_mo_179947
