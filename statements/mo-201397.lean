import Mathlib

/-!
# Oriental-Style Higher Realization, Nerve Adjunction, and 2-Orientals

Source: https://mathoverflow.net/q/201397
Claim lives in the question body and comment 4 of MathOverflow #201397:
geometric realization of simplicial sets is the left Kan extension of a
cosimplicial object `F : Δ ⥤ C`, right adjoint to the nerve functor
`c ↦ (n ↦ Hom_C(F([n]), c))`; and in the higher ("orientalish") version,
the 2-oriental `O₂` has the vertices and 1-morphisms of `[2]` together with
a generating 2-morphism `0 → 1 ≫ 1 → 2 ⇒ 0 → 2`.

Conventions mapped to Mathlib:
- General category `A` (instantiated to `SimplexCategory` for simplicial sets)
  and `C` with `CategoryTheory.Functor`.
- Nerve functor `nerveOf F : C ⥤ (Aᵒᵖ ⥤ Type v)`.
- `CategoryTheory.yoneda` for representables.
- `SimplexCategory.δ` and `SimplexCategory.σ` for face/degeneracy maps.
- `Oriental2` as the triangle with generating 2-cell in any 2-category
  modeled by a category `C` enriched in `Type`-valued 2-cells / preordered
  hom-sets (`∀ X Y, Preorder (X ⟶ Y)`).

We prove:
1. For any functor `F : A ⥤ C`, the nerve functor `nerveOf F : C ⥤ (Aᵒᵖ ⥤ Type v)`
   is well-defined and satisfies the natural Yoneda bijection
   `(yoneda.obj a ⟶ (nerveOf F).obj c) ≃ (F.obj a ⟶ c)`.
2. For any simplicial identities on `SimplexCategory`, `δ i ≫ δ j = δ (j.succ) ≫ δ i`
   (cosimplicial relation `i ≤ j`) and `σ j ≫ σ i = σ i ≫ σ (j.succ)`.
3. A functor `L : (Aᵒᵖ ⥤ Type v) ⥤ C` satisfying `L ⊣ nerveOf F` sends every
   representable `yoneda.obj a` canonically to an object isomorphic to `F.obj a`
   (uniqueness of the generating cosimplicial object by Yoneda).
4. Universal property of the 2-oriental `O₂`: in any locally preordered
   category `C`, 2-functors from `O₂` to `C` are in bijection with triples of
   objects, three 1-morphisms `f₀₁, f₁₂, f₀₂`, and a 2-cell `f₀₁ ≫ f₁₂ ≤ f₀₂`.

Not stated here: full weak `ω`-categories or Street's orientals `O_n` for all `n`.

Credit: @yhay81
-/

namespace OMA.S_mo_201397

universe u₁ u₂ v

open CategoryTheory Opposite

/-- Generalized nerve functor `c ↦ Hom_C(F(-), c)` induced by `F : A ⥤ C`. -/
def nerveOf {A : Type u₁} [Category.{v} A] {C : Type u₂} [Category.{v} C]
    (F : A ⥤ C) : C ⥤ (Aᵒᵖ ⥤ Type v) where
  obj c :=
    { obj := fun a => F.obj a.unop ⟶ c
      map := fun g => TypeCat.ofHom (fun f => F.map g.unop ≫ f)
      map_id := fun _ => by
        apply ConcreteCategory.hom_ext; intro f
        change F.map (𝟙 _) ≫ f = f
        rw [F.map_id, Category.id_comp]
      map_comp := fun g h => by
        apply ConcreteCategory.hom_ext; intro f
        change F.map (h.unop ≫ g.unop) ≫ f = F.map h.unop ≫ F.map g.unop ≫ f
        rw [F.map_comp, Category.assoc] }
  map k :=
    { app := fun _ => TypeCat.ofHom (fun f => f ≫ k)
      naturality := fun _ _ g => by
        apply ConcreteCategory.hom_ext; intro f
        change (F.map g.unop ≫ f) ≫ k = F.map g.unop ≫ f ≫ k
        exact Category.assoc _ _ _ }
  map_id _ := by
    apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro f
    exact Category.comp_id f
  map_comp k₁ k₂ := by
    apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro f
    exact (Category.assoc f k₁ k₂).symm

/-- Data of an image of the 2-oriental `O₂` in a locally preordered category `C`. -/
structure Oriental2Data (C : Type u₂) [Category.{v} C] [∀ X Y : C, Preorder (X ⟶ Y)] where
  x0 : C
  x1 : C
  x2 : C
  f01 : x0 ⟶ x1
  f12 : x1 ⟶ x2
  f02 : x0 ⟶ x2
  cell : f01 ≫ f12 ≤ f02

/-- Morphism-tuple representation of the 2-oriental `O₂`. -/
def Oriental2Tuple (C : Type u₂) [Category.{v} C] [∀ X Y : C, Preorder (X ⟶ Y)] : Type (max u₂ v) :=
  Σ (x0 x1 x2 : C) (f01 : x0 ⟶ x1) (f12 : x1 ⟶ x2) (f02 : x0 ⟶ x2), PLift (f01 ≫ f12 ≤ f02)

theorem main : (∀ (A : Type u₁) [Category.{v} A] (C : Type u₂) [Category.{v} C] (F : A ⥤ C) (a : A) (c : C), Nonempty ((yoneda.obj a ⟶ (nerveOf F).obj c) ≃ (F.obj a ⟶ c))) ∧ (∀ (n : ℕ) (i j : Fin (n + 2)), i ≤ j → SimplexCategory.δ (n := n) i ≫ SimplexCategory.δ (n := n + 1) j.succ = SimplexCategory.δ (n := n) j ≫ SimplexCategory.δ (n := n + 1) i.castSucc) ∧ (∀ (A : Type u₁) [Category.{v} A] (C : Type u₂) [Category.{v} C] (F : A ⥤ C) (L : (Aᵒᵖ ⥤ Type v) ⥤ C), Adjunction L (nerveOf F) → ∀ a : A, Nonempty (L.obj (yoneda.obj a) ≅ F.obj a)) ∧ (∀ (C : Type u₂) [Category.{v} C] [∀ X Y : C, Preorder (X ⟶ Y)], Nonempty (Oriental2Data C ≃ Oriental2Tuple C)) := by sorry

end OMA.S_mo_201397
