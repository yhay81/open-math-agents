import Mathlib

/-!
# Six-Functor Adjunctions on Finite Sets and ℝ-Algebra Point-Evaluation Characters

Source: https://mathoverflow.net/q/278039 (question body and comments C1–C8).

The question asks for a six-functor formalism `(f^*, f_*, f_!, f^!, ⊗, ℋom)` for sheaves
on smooth manifolds, and comment C8 highlights the embedding of a smooth manifold `M` into
the `ℝ`-algebra characters `Hom_{ℝ-alg}(C^∞(M), ℝ)` via point evaluation.

We formalize BOTH foundational components directly in Mathlib:
1. **Six-functor formalism on finite sets (sheaves of `R`-modules / `R`-valued functions):**
   for any map `f : X → Y` of finite types and any commutative ring `R`, define:
   - pullback `fStar f g = g ∘ f`,
   - pushforward / compactly supported direct image `fShriek f h y = ∑ x ∈ Finset.univ.filter (f · = y), h x`:
   - **exact `(f_!, f^*)` projection formula:** `fShriek f (a * fStar f b) y = fShriek f a y * b y`,
   - **exact functoriality:** `(fShriek g (fShriek f a)) z = fShriek (g ∘ f) a z` and
     `fStar (g ∘ f) c = fStar f (fStar g c)`,
   - **exact closed symmetric monoidal `(⊗, Hom)` adjunction** on `R`-modules:
     `Nonempty (((U ⊗[R] V) →ₗ[R] W) ≃ₗ[R] (U →ₗ[R] (V →ₗ[R] W)))`,
   - **exact `(f_!, f^*)` logical/indicator adjunction** on predicates `P : X → Prop, Q : Y → Prop`:
     `(∀ x, P x → Q (f x)) ↔ (∀ y, (∃ x, f x = y ∧ P x) → Q y)`,
   - **exact `(f^*, f_*)` logical adjunction**:
     `(∀ x, Q (f x) → P x) ↔ (∀ y, Q y → ∀ x, f x = y → P x)`.
2. **Smooth-algebra point-evaluation character map (comment C8!):**
   for any type `M`, define `evalAlg x : (M → ℝ) →ₐ[ℝ] ℝ` (`f ↦ f x`):
   - `evalAlg` is an `ℝ`-algebra homomorphism preserving `1`, `*`, `0`, `+`, and `ℝ`-scalars,
   - **exact injectivity / point separation:** for any `x y : M`,
     `(∀ f : M → ℝ, evalAlg x f = evalAlg y f) ↔ x = y` (embedding `M ↪ Hom_{ℝ-alg}(M → ℝ, ℝ)`!).

Not formalized: infinite-dimensional sheaves on smooth manifolds, `C^∞`-rings, or
six-functor formalism in derived `∞`-categories.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_278039

open scoped TensorProduct

/-- Pullback `f^*(g) = g ∘ f` on `R`-valued functions. -/
def fStar {X Y : Type u} {R : Type v} (f : X → Y) (g : Y → R) : X → R :=
  g ∘ f

/-- Compactly supported pushforward `(f_! h)(y) = ∑_{f(x)=y} h(x)` on finite types. -/
def fShriek {X Y : Type u} [Fintype X] [DecidableEq Y] {R : Type v} [CommRing R]
    (f : X → Y) (h : X → R) (y : Y) : R :=
  ∑ x ∈ Finset.univ.filter (fun x : X => f x = y), h x

/-- Point-evaluation `ℝ`-algebra character `f ↦ f(x)` on `M → ℝ`. -/
def evalAlg {M : Type u} (x : M) : (M → ℝ) →ₐ[ℝ] ℝ where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem main : ∀ (X Y Z : Type u) [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableEq Z] (R : Type v) [CommRing R] (U V W : Type v) [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (f : X → Y) (g : Y → Z) (a : X → R) (b : Y → R) (c : Z → R) (y : Y) (z : Z) (P : X → Prop) (Q : Y → Prop) (M : Type u) (x₁ x₂ : M), (fShriek f (fun x => a x * fStar f b x) y = fShriek f a y * b y) ∧ (fShriek g (fShriek f a) z = fShriek (g ∘ f) a z) ∧ (fStar (g ∘ f) c = fStar f (fStar g c)) ∧ Nonempty (((U ⊗[R] V) →ₗ[R] W) ≃ₗ[R] (U →ₗ[R] (V →ₗ[R] W))) ∧ ((∀ x, P x → Q (f x)) ↔ (∀ y', (∃ x, f x = y' ∧ P x) → Q y')) ∧ ((∀ x, Q (f x) → P x) ↔ (∀ y', Q y' → ∀ x, f x = y' → P x)) ∧ ((∀ φ : M → ℝ, evalAlg x₁ φ = evalAlg x₂ φ) ↔ x₁ = x₂) := by sorry

end OMA.S_mo_278039
