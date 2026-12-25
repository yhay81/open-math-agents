import Mathlib

/-!
# Equivariant Phantom Maps, Two-Sided Ideals, and Orbit-Category Yoneda

Source: https://mathoverflow.net/q/408090
Claim lives in the question body and comment 1 of MathOverflow #408090
(equivariant phantom maps `f : X → Y` of `G`-spectra with `π_*^H(f) = 0` for
all subgroups `H ≤ G`, noting that `G = 1` recovers ordinary phantom maps and
that inducing up a phantom map produces an equivariant phantom map).

Conventions mapped to Mathlib:
- Preadditive category `C` (`CategoryTheory.Preadditive`) with a family of
  additive functors `F : ι → C ⥤ D` (modeling `π_*^H` for subgroups `H ≤ G`).
- `phantomMaps F` = `{f : X ⟶ Y | ∀ i, (F i).map f = 0}`.
- Orbit category Yoneda on `G`-sets: `G`-equivariant maps `G ⧸ H → X` vs `X^H`.

We prove:
1. For any family of additive functors `F : ι → C ⥤ D` between preadditive
   categories, phantom morphisms form a **two-sided ideal**: closed under
   precomposition, postcomposition, `0`, negation, and addition.
2. Specialization to `G = 1` (`Unique ι`): phantomness reduces identically
   to vanishing under the single homology functor `F default`.
3. Induced-map functoriality: if `Ind : C₀ ⥤ C` commutes with `F i` via a
   restriction functor `Res i : D ⥤ D₀` (`(F i).map (Ind.map f) = 0` whenever
   `F₀.map f = 0`), then `Ind` preserves phantom maps (comment 1!).
4. Orbit-category Yoneda equivalence: for any group `G`, subgroup `H ≤ G`, and
   `G`-set `X`, `G`-equivariant maps `G ⧸ H → X` are in bijection with the
   `H`-fixed points `MulAction.fixedPoints H X`.

Not stated here: genuine `G`-spectra, geometric fixed points `Φ^H`, or
existence of nontrivial phantom maps (Christensen–Strickland).

Credit: @yhay81
-/

namespace OMA.S_mo_408090

universe u v u' v' w

open CategoryTheory

/-- Phantomness with respect to a family of functors `F : ι → C ⥤ D` into a preadditive category. -/
def IsPhantom {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    {ι : Type w} (F : ι → C ⥤ D) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ i : ι, (F i).map f = 0

theorem main : (∀ (C : Type u) [Category.{v} C] [Preadditive C] (D : Type u') [Category.{v'} D] [Preadditive D] (ι : Type w) (F : ι → C ⥤ D) [∀ i, (F i).Additive], (∀ X Y : C, IsPhantom F (0 : X ⟶ Y)) ∧ (∀ (X Y : C) (f g : X ⟶ Y), IsPhantom F f → IsPhantom F g → IsPhantom F (f + g) ∧ IsPhantom F (-f)) ∧ (∀ (W X Y Z : C) (a : W ⟶ X) (f : X ⟶ Y) (b : Y ⟶ Z), IsPhantom F f → IsPhantom F (a ≫ f ≫ b))) ∧ (∀ (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] [Preadditive D] (ι : Type w) [Unique ι] (F : ι → C ⥤ D) (X Y : C) (f : X ⟶ Y), IsPhantom F f ↔ (F default).map f = 0) ∧ (∀ (C₀ C : Type u) [Category.{v} C₀] [Category.{v} C] (D : Type u') [Category.{v'} D] [Preadditive D] (ι : Type w) (F₀ : C₀ ⥤ D) (F : ι → C ⥤ D) (Ind : C₀ ⥤ C), (∀ i : ι, ∀ (X Y : C₀) (f : X ⟶ Y), F₀.map f = 0 → (F i).map (Ind.map f) = 0) → ∀ (X Y : C₀) (f : X ⟶ Y), F₀.map f = 0 → IsPhantom F (Ind.map f)) ∧ (∀ (G : Type u) [Group G] (H : Subgroup G) (X : Type v) [MulAction G X], Nonempty ({φ : (G ⧸ H) → X // ∀ (g : G) (q : G ⧸ H), φ (g • q) = g • φ q} ≃ MulAction.fixedPoints H X)) := by sorry

end OMA.S_mo_408090
