import Mathlib

/-!
# Projective Model-Structure Axioms on Simplicial Presheaves and Localization

Source: https://mathoverflow.net/questions/472500

MathOverflow question 472500 sets up the category of simplicial presheaves
`sPre(PL) = Fun(PL^{op}, sSet)` with the Yoneda embedding `y`, endows it with
the projective model structure (objectwise weak equivalences and fibrations,
cofibrations determined by the left lifting property), and localizes with respect
to a class of `τ`-hypercovers `H_τ` via `τ`-local equivalences.

This statement formalizes the exact categorical foundations for an arbitrary
small category `C` and any target category `M` equipped with classes of weak
equivalences `W`, fibrations `F`, and cofibrations `Cof` (in particular
`M = sSet` with the Kan-Quillen model structure):
1. Objectwise weak equivalences `objW` in `Cᵒᵖ ⥤ M` satisfy 2-out-of-3, contain
   all isomorphisms, and are closed under retracts.
2. Objectwise fibrations `objF` contain all isomorphisms, are closed under
   composition and retracts, and satisfy the right lifting property against every
   morphism with the left lifting property against `objF ∩ objW` (the projective
   cofibrations `projCof`).
3. Projective cofibrations `projCof` contain all isomorphisms and are closed under
   composition, retracts, and pushouts (whenever they exist).
4. The Yoneda embedding `yoneda : C ⥤ (Cᵒᵖ ⥤ Type v)` is fully faithful and
   preserves all limits that exist in `C`.
5. For any class `S` of morphisms in a category `E`, the class of `S`-local
   equivalences (morphisms inducing bijections on `Hom(-, Z)` for every `S`-local
   object `Z`) contains `S` and all isomorphisms, satisfies 2-out-of-3, and is
   closed under composition and retracts.

What is not stated: the explicit Kan-Quillen model structure on `sSet`, the
small-object argument for factorizations in `sPre(PL)`, or the Morel-Voevodsky /
Dugger partition-of-unity theorem identifying hypercover localization on `PL`.

Credit: @yhay81
-/

open CategoryTheory

universe v u v₂ u₂

namespace OMA.S_mo_472500

/-- A morphism `i : A ⟶ B` has the left lifting property against `p : X ⟶ Y`. -/
def HasLLP {E : Type u} [Category.{v} E] {A B X Y : E} (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ (u : A ⟶ X) (v : B ⟶ Y), u ≫ p = i ≫ v → ∃ l : B ⟶ X, i ≫ l = u ∧ l ≫ p = v

/-- `f` is a retract of `g` in the arrow category of `E`. -/
def IsRetract {E : Type u} [Category.{v} E] {A B C D : E} (f : A ⟶ B) (g : C ⟶ D) : Prop :=
  ∃ (i₁ : A ⟶ C) (r₁ : C ⟶ A) (i₂ : B ⟶ D) (r₂ : D ⟶ B),
    i₁ ≫ r₁ = 𝟙 A ∧ i₂ ≫ r₂ = 𝟙 B ∧ i₁ ≫ g = f ≫ i₂ ∧ r₁ ≫ f = g ≫ r₂

/-- Objectwise membership of a natural transformation in a morphism class `K`. -/
def ObjClass {C : Type u} [Category.{v} C] {M : Type u₂} [Category.{v₂} M]
    (K : ∀ {X Y : M}, (X ⟶ Y) → Prop) {F G : Cᵒᵖ ⥤ M} (η : F ⟶ G) : Prop :=
  ∀ X : Cᵒᵖ, K (η.app X)

/-- A class of morphisms `K` satisfies the 2-out-of-3 property. -/
def TwoOutOfThree {E : Type u} [Category.{v} E] (K : ∀ {X Y : E}, (X ⟶ Y) → Prop) : Prop :=
  ∀ {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z),
    (K f → K g → K (f ≫ g)) ∧ (K f → K (f ≫ g) → K g) ∧ (K g → K (f ≫ g) → K f)

/-- A class of morphisms `K` is closed under retracts. -/
def RetractClosed {E : Type u} [Category.{v} E] (K : ∀ {X Y : E}, (X ⟶ Y) → Prop) : Prop :=
  ∀ {A B C D : E} (f : A ⟶ B) (g : C ⟶ D), IsRetract f g → K g → K f

/-- Left lifting property against a class `R`. -/
def LLPClass {E : Type u} [Category.{v} E] (R : ∀ {X Y : E}, (X ⟶ Y) → Prop)
    {A B : E} (i : A ⟶ B) : Prop :=
  ∀ {X Y : E} (p : X ⟶ Y), R p → HasLLP i p

/-- An object `Z` is `S`-local if precomposition with every `s ∈ S` is bijective. -/
def IsLocalObj {E : Type u} [Category.{v} E] (S : ∀ {A B : E}, (A ⟶ B) → Prop) (Z : E) : Prop :=
  ∀ {A B : E} (s : A ⟶ B), S s → Function.Bijective (fun h : B ⟶ Z => s ≫ h)

/-- A morphism `f` is an `S`-local equivalence if precomposition induces a bijection on `Hom(-, Z)` for all `S`-local `Z`. -/
def LocalEquiv {E : Type u} [Category.{v} E] (S : ∀ {A B : E}, (A ⟶ B) → Prop)
    {X Y : E} (f : X ⟶ Y) : Prop :=
  ∀ Z : E, IsLocalObj S Z → Function.Bijective (fun h : Y ⟶ Z => f ≫ h)

theorem main : (∀ (C : Type u) [Category.{v} C] (M : Type u₂) [Category.{v₂} M] (W F : ∀ {X Y : M}, (X ⟶ Y) → Prop), TwoOutOfThree W → (∀ {X Y : M} (f : X ⟶ Y), IsIso f → W f) → RetractClosed W → (∀ {X Y : M} (f : X ⟶ Y), IsIso f → F f) → (∀ {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z), F f → F g → F (f ≫ g)) → RetractClosed F → TwoOutOfThree (ObjClass (C := C) W) ∧ (∀ {G H : Cᵒᵖ ⥤ M} (η : G ⟶ H), IsIso η → ObjClass W η) ∧ RetractClosed (ObjClass (C := C) W) ∧ (∀ {G H : Cᵒᵖ ⥤ M} (η : G ⟶ H), IsIso η → ObjClass F η) ∧ (∀ {G H K : Cᵒᵖ ⥤ M} (η : G ⟶ H) (θ : H ⟶ K), ObjClass F η → ObjClass F θ → ObjClass F (η ≫ θ)) ∧ RetractClosed (ObjClass (C := C) F) ∧ (∀ {A B X Y : Cᵒᵖ ⥤ M} (i : A ⟶ B) (p : X ⟶ Y), LLPClass (fun f => ObjClass F f ∧ ObjClass W f) i → ObjClass F p → ObjClass W p → HasLLP i p)) ∧ (∀ (E : Type u) [Category.{v} E] (R : ∀ {X Y : E}, (X ⟶ Y) → Prop), (∀ {A B : E} (i : A ⟶ B), IsIso i → LLPClass R i) ∧ (∀ {A B C : E} (i : A ⟶ B) (j : B ⟶ C), LLPClass R i → LLPClass R j → LLPClass R (i ≫ j)) ∧ RetractClosed (LLPClass R) ∧ (∀ {A B C D : E} (i : A ⟶ B) (f : A ⟶ C) (g : B ⟶ D) (j : C ⟶ D), IsPushout i f g j → LLPClass R i → LLPClass R j)) ∧ (∀ (C : Type u) [Category.{v} C], (yoneda (C := C)).Full ∧ (yoneda (C := C)).Faithful ∧ (∀ {J : Type v} [Category.{v} J] (K : J ⥤ C) (c : Limits.Cone K), Limits.IsLimit c → Nonempty (Limits.IsLimit ((yoneda (C := C)).mapCone c)))) ∧ (∀ (E : Type u) [Category.{v} E] (S : ∀ {A B : E}, (A ⟶ B) → Prop), (∀ {A B : E} (f : A ⟶ B), S f → LocalEquiv S f) ∧ (∀ {A B : E} (f : A ⟶ B), IsIso f → LocalEquiv S f) ∧ TwoOutOfThree (LocalEquiv S) ∧ RetractClosed (LocalEquiv S)) := by sorry

end OMA.S_mo_472500
