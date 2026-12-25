import Mathlib

/-!
# Weakly Monoidal Categories and Localization of Associators (MO 370172)

Source: https://mathoverflow.net/q/370172
Claims live in Question body (bullets 1–2) and Comment C[4]:
- Question notes two ways a tensor product on a model category is "weakly monoidal":
  1. Multitensors `⊗_n` with a zigzag of natural weak equivalences
     `X ⊗_2 (Y ⊗_2 Z) → ⊗_3(X, Y, Z) ← (X ⊗_2 Y) ⊗_2 Z`.
  2. Two binary tensor products `⊗, ⊗'` linked by a natural weak equivalence `η : ⊗ ⇒ ⊗'`, where
     `⊗'` is associative up to isomorphism and `⊗` is closed.
- Comment C[4] notes that the opposite of a lax monoidal category is a colax monoidal category.

Conventions mapped to Mathlib:
- Given categories `𝒞 : Type u₁`, `𝒟 : Type u₂` (`[Category.{v} 𝒞]`, `[Category.{v} 𝒟]`), a class
  of weak equivalences `W : MorphismProperty 𝒞`, and a functor `L : 𝒞 ⥤ 𝒟` inverting `W`
  (`W.IsInvertedBy L`):
  1. Every zigzag `A —f→ C ←g— B` with `W f` and `W g` induces an isomorphism
     `e : L.obj A ≅ L.obj B` in `𝒟` with `e.hom ≫ L.map g = L.map f` and
     `e.inv ≫ L.map f = L.map g`.
  2. Given two bifunctors `F, G : 𝒞 ⥤ 𝒞 ⥤ 𝒞` (curried) with a family `η X Y : F(X,Y) ⟶ G(X,Y)`
     such that `∀ X Y, W (η X Y)`, if `F` preserves `W` in both variables and `G` admits an
     associator isomorphism `G(G(X,Y), Z) ≅ G(X, G(Y,Z))` for all `X, Y, Z`, then `L` maps `F` to
     a bifunctor admitting an isomorphism
     `L.obj ((F.obj ((F.obj X).obj Y)).obj Z) ≅ L.obj ((F.obj X).obj ((F.obj Y).obj Z))`.
  3. Whenever `F` admits a right adjoint `H` (closedness), `F` preserves all colimits
     (`Limits.PreservesColimitsOfSize`).
  4. Opposite duality (C[4]): reversing any cospan `A —f→ C ←g— B` yields a span
     `B.op ←g.op— C.op —f.op→ A.op` in `𝒞ᵒᵖ` with `W.op g.op` and `W.op f.op`.

What is not stated: Lurie's Higher Algebra 4.1.7 localization of `∞`-operads, the Lax Gray tensor
product on marked cubical sets / complicial sets, naturality of the transported associator, or
pentagon coherence.

Credit: @yhay81
-/

universe u₁ u₂ v

namespace OMA.S_mo_370172

open CategoryTheory

/-- Induced isomorphism `L.obj A ≅ L.obj B` from a zigzag `A —f→ C ←g— B` inverted by `L`,
transport of associativity from `G` to a weakly equivalent bifunctor `F` preserving `W`,
colimit preservation from closedness, and opposite lax/colax duality. -/
theorem main : ∀ (𝒞 : Type u₁) [Category.{v} 𝒞] (𝒟 : Type u₂) [Category.{v} 𝒟] (W : MorphismProperty 𝒞) (L : 𝒞 ⥤ 𝒟), W.IsInvertedBy L → (∀ {A B C : 𝒞} (f : A ⟶ C) (g : B ⟶ C), W f → W g → ∃ e : L.obj A ≅ L.obj B, e.hom ≫ L.map g = L.map f ∧ e.inv ≫ L.map f = L.map g) ∧ (∀ (F G : 𝒞 ⥤ 𝒞 ⥤ 𝒞) (η : ∀ X Y : 𝒞, (F.obj X).obj Y ⟶ (G.obj X).obj Y), (∀ X Y : 𝒞, W (η X Y)) → (∀ (X : 𝒞) {Y₁ Y₂ : 𝒞} (f : Y₁ ⟶ Y₂), W f → W ((F.obj X).map f)) → (∀ {X₁ X₂ : 𝒞} (f : X₁ ⟶ X₂) (Y : 𝒞), W f → W ((F.map f).app Y)) → (∀ X Y Z : 𝒞, (G.obj ((G.obj X).obj Y)).obj Z ≅ (G.obj X).obj ((G.obj Y).obj Z)) → ∀ X Y Z : 𝒞, Nonempty (L.obj ((F.obj ((F.obj X).obj Y)).obj Z) ≅ L.obj ((F.obj X).obj ((F.obj Y).obj Z)))) ∧ (∀ (F H : 𝒞 ⥤ 𝒞), (F ⊣ H) → Limits.PreservesColimitsOfSize.{v, v} F) ∧ (∀ {A B C : 𝒞} (f : A ⟶ C) (g : B ⟶ C), W f → W g → W.op g.op ∧ W.op f.op ∧ Nonempty (Opposite.op C ⟶ Opposite.op B) ∧ Nonempty (Opposite.op C ⟶ Opposite.op A)) := by sorry

end OMA.S_mo_370172
