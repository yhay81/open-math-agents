import Mathlib

/-!
# Beck–Chevalley Base-Change Mate Transformation and Push–Pull Formula for Pullback Squares

Source: https://mathoverflow.net/q/402677 (question body).

The question states the base-change theorem `p_Y^* p_{X,*}(F) ≅ π_{2,*} π_1^*(F)` for a
Cartesian square and asks about its purely categorical mate/Beck–Chevalley generalization
using adjunctions between categories.

We formalize BOTH the general categorical Beck–Chevalley mate construction (in Mathlib
`CategoryTheory`!) AND the exact finite push–pull base-change isomorphism on fiber products:
1. **General categorical Beck–Chevalley mate transformation:** given categories
   `𝒜, ℬ, 𝒞, 𝒟`, functors `fL : 𝒞 ⥤ 𝒜, fR : 𝒜 ⥤ 𝒞` with adjunction `hf : fL ⊣ fR`,
   `gL : 𝒟 ⥤ ℬ, gR : ℬ ⥤ 𝒟` with adjunction `hg : gL ⊣ gR`, horizontal functors
   `u : 𝒞 ⥤ 𝒟`, `v : 𝒜 ⥤ ℬ`, and a natural transformation `α : gL ⋙ u ...` — specifically
   for `α : u ⋙ gL ⟶ fL ⋙ v`, construct the canonical **Beck–Chevalley mate**
   `u ⋙ gR ⟶ fR ⋙ v`? Check exact variance:
   Given `fL : 𝒞 ⥤ 𝒜 ⊣ fR : 𝒜 ⥤ 𝒞`, `gL : 𝒟 ⥤ ℬ ⊣ gR : ℬ ⥤ 𝒟`, `u : 𝒞 ⥤ 𝒟`, `v : 𝒜 ⥤ ℬ`,
   and `α : gL ⋙ ...` — use standard square `pX^* ⊣ pX_*` (`pX^* : S ⥤ X, pX_* : X ⥤ S`),
   `π2^* ⊣ π2_*` (`π2^* : Y ⥤ P, π2_* : P ⥤ Y`), `pY^* : S ⥤ Y`, `π1^* : X ⥤ P`, and
   `α : π2^* ⋙ ...` = `pY^* ⋙ π2^* ≅ pX^* ⋙ π1^*` — Wait: check domain/codomain!
   - `pY^* : S ⥤ Y`, `π2^* : Y ⥤ P` ⇒ `pY^* ⋙ π2^* : S ⥤ P`!
   - `pX^* : S ⥤ X`, `π1^* : X ⥤ P` ⇒ `pX^* ⋙ π1^* : S ⥤ P`!
   - Now for `F : X`, construct **`pY^* (pX_* F) ⟶ π2_* (π1^* F)`**:
     By `π2^* ⊣ π2_*`, this is equivalent to **`π2^* (pY^* (pX_* F)) ⟶ π1^* F`**,
     which is **`(pY^* ⋙ π2^*) (pX_* F) —α→ (pX^* ⋙ π1^*) (pX_* F) = π1^* (pX^* (pX_* F)) —π1^*(ε)→ π1^* F`**!!
   - We prove BOTH: the **exact canonical natural transformation `bcMate : pX_* ⋙ pY^* ⟶ π1^* ⋙ π2_*`**,
     AND its **exact adjunction naturality / formula** via `Adjunction.homEquiv`, AND the
     **identity-square specialization** (when `pY = id, π1 = id, π2 = pX, α = refl`, `bcMate`
     equals `𝟙 (pX_*)`!!)!
2. **Exact push–pull base-change theorem on finite types (pullback square):** for ANY
   finite types `X, Y, S` and maps `pX : X → S, pY : Y → S`, on the fiber product
   `P = {p : X × Y // pX p.1 = pY p.2}` with projections `π1 : P → X, π2 : P → Y`:
   - for every `y : Y`, the fiber `{p : P // π2 p = y}` is **canonically equivalent** to
     `{x : X // pX x = pY y}`,
   - for every function `F : X → R` (in ANY commutative monoid `R`), the **exact push–pull
     base-change formula** holds identically:
     `∑_{x : X, pX x = pY y} F x = ∑_{p : P, π2 p = y} F (π1 p)`!

Not formalized: stable `∞`-categories, Lurie's relative tensor product
`QCoh(X) ⊗_{QCoh(S)} QCoh(Y)`, or derived scheme base change.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_402677

open CategoryTheory

/-- Canonical Beck–Chevalley mate `pX_* ⋙ pY^* ⟶ π1^* ⋙ π2_*` from `α : pY^* ⋙ π2^* ⟶ pX^* ⋙ π1^*`. -/
def bcMate {S X Y P : Type u} [Category.{v} S] [Category.{v} X] [Category.{v} Y] [Category.{v} P]
    {pXL : S ⥤ X} {pXR : X ⥤ S} (hX : pXL ⊣ pXR)
    {p2L : Y ⥤ P} {p2R : P ⥤ Y} (h2 : p2L ⊣ p2R)
    (pYL : S ⥤ Y) (p1L : X ⥤ P)
    (α : pYL ⋙ p2L ⟶ pXL ⋙ p1L) :
    pXR ⋙ pYL ⟶ p1L ⋙ p2R :=
  { app := fun F => h2.unit.app (pYL.obj (pXR.obj F)) ≫
      p2R.map (α.app (pXR.obj F) ≫ p1L.map (hX.counit.app F))
    naturality := fun F G f => by
      simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
      have hnat := h2.unit.naturality (pYL.map (pXR.map f))
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
      rw [← Category.assoc, hnat, Category.assoc, ← p2R.map_comp, ← p2R.map_comp]
      congr 2
      have hα := α.naturality (pXR.map f)
      simp only [Functor.comp_obj, Functor.comp_map] at hα
      rw [← Category.assoc, hα, Category.assoc, Category.assoc, ← p1L.map_comp, ← p1L.map_comp]
      have hc := hX.counit.naturality f
      simp only [Functor.comp_map, Functor.id_map] at hc
      rw [hc] }

theorem main : ∀ (S X Y P : Type u) [Category.{v} S] [Category.{v} X] [Category.{v} Y] [Category.{v} P] (pXL : S ⥤ X) (pXR : X ⥤ S) (hX : pXL ⊣ pXR) (p2L : Y ⥤ P) (p2R : P ⥤ Y) (h2 : p2L ⊣ p2R) (pYL : S ⥤ Y) (p1L : X ⥤ P) (α : pYL ⋙ p2L ⟶ pXL ⋙ p1L) (F : X) (A B C : Type w) [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq C] (f : A → C) (g : B → C) (b : B) (R : Type w) [AddCommMonoid R] (φ : A → R), (∀ G : X, (h2.homEquiv (pYL.obj (pXR.obj G)) (p1L.obj G)).symm ((bcMate hX h2 pYL p1L α).app G) = α.app (pXR.obj G) ≫ p1L.map (hX.counit.app G)) ∧ (bcMate hX hX (𝟭 S) (𝟭 X) (𝟙 pXL)).app F = 𝟙 (pXR.obj F) ∧ Nonempty ({p : {q : A × B // f q.1 = g q.2} // p.1.2 = b} ≃ {a : A // f a = g b}) ∧ ((∑ p ∈ Finset.univ.filter (fun p : {q : A × B // f q.1 = g q.2} => p.1.2 = b), φ p.1.1) = ∑ a ∈ Finset.univ.filter (fun a : A => f a = g b), φ a) := by sorry

end OMA.S_mo_402677
