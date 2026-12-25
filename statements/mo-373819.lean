import Mathlib

/-!
# Relative Sullivan Extensions `(A ⊗ Λx, d)` of Graded DGAs: Universal Property and Lifting (MO 373819)

Source: https://mathoverflow.net/q/373819
Claims live in Question body:
- Question asks about the existence of **relative minimal Sullivan models** in equivariant
  rational homotopy theory: extending a base differential graded algebra `(A, d_A)` by a free
  exterior generator `x` of odd degree with `dx = z` (for an even cocycle `z`), giving the left
  lifting property against surjective quasi-isomorphisms (acyclic fibrations).

Conventions mapped to Mathlib:
- Model a `ℤ/2`-graded commutative-underlying differential graded `K`-algebra (for a commutative
  ring `K : Type u`) as a triple `(A, σ, dA)` where `A : Type u` is a `CommRing` / `K`-algebra,
  `σ : A →ₐ[K] A` is the parity involution (`σ ∘ σ = id`), and `dA : A →ₗ[K] A` is a square-zero
  odd graded derivation (`dA (dA a) = 0`, `dA (σ a) = - σ (dA a)`, and
  `dA (a * b) = dA a * b + σ a * dA b`).
- Given an even element `z : A` (`σ z = z`), define the **relative Sullivan extension**
  `extMul σ` and `extSig σ` and `extDiff σ dA z` on `A × A` (representing `a + b · x` with
  `x² = 0`, `x · a = σ(a) · x`, `σ(x) = -x`, `dx = z`):
  - `(a₁, b₁) * (a₂, b₂) := (a₁ * a₂, a₁ * b₂ + b₁ * σ a₂)`
  - `σ'(a, b) := (σ a, - σ b)`
  - `d'(a, b) := (dA a + σ b * z, dA b)`
- We prove:
  1. **Graded DGA structure & exact square-zero criterion**: `extMul σ` is associative with unit
     `(1, 0)`, `σ'` is a multiplicative involution anticommuting with `d'`, `d'` satisfies the
     exact graded Leibniz rule, `d'(0, 1) = (z, 0)`, and **`d' ∘ d' = 0 ↔ dA z = 0`**!
  2. **Universal property**: when `dA z = 0`, for any graded DGA `(B, σB, dB)` and graded DGA
     hom `f : A → B`, graded DGA homs `g : A × A → B` extending `f` (`g (a, 0) = f a`) are in
     exact bijection with odd bounding cochains `{b : B // σB b = -b ∧ dB b = f z ∧ ∀ a, b * f a = f (σ a) * b ∧ b * b = 0}`!
  3. **Left lifting property against surjective acyclic fibrations** (commutative-in-target case
     with odd `x` lifting over an odd-square-zero surjective graded DGA hom `p : B → C`): given
     `f : A → B` and `b₀ : B` with `p b₀ = h (0, 1)` and `dB b₀ - f z ∈ ker p`, acyclicity of
     `ker p` corrects `b₀` by `y ∈ ker p` (`dB y = dB b₀ - f z`) to an exact bounding cochain
     `b := b₀ - y` with `p b = h (0, 1)` and `dB b = f z`!
  4. **`G`-equivariance**: any group `G` acting on `(A, σ, dA)` by graded DGA automorphisms fixing
     `z` acts on `(A × A, extMul, extSig, extDiff)` by graded DGA automorphisms via `(a, b) ↦ (γ a, γ b)`.

What is not stated: infinite towers of Sullivan extensions, finite-type minimal models of
topological spaces, or Scull's model structure on the orbit category of a finite group `G`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_373819

/-- Predicate for a `ℤ/2`-graded differential graded algebra `(A, σ, d)` over `K`. -/
def IsGradedDGA {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (σ : A →ₐ[K] A) (d : A →ₗ[K] A) : Prop :=
  (∀ a : A, σ (σ a) = a) ∧
  (∀ a : A, d (d a) = 0) ∧
  (∀ a : A, d (σ a) = -σ (d a)) ∧
  (∀ a b : A, d (a * b) = d a * b + σ a * d b)

/-- Multiplication on the exterior relative extension `A ⊕ A·x` (`x² = 0`, `x a = σ a · x`). -/
def extMul {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (σ : A →ₐ[K] A) (p q : A × A) : A × A :=
  (p.1 * q.1, p.1 * q.2 + p.2 * σ q.1)

/-- Parity involution `σ'(a, b) = (σ a, -σ b)` on `A ⊕ A·x`. -/
def extSig {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (σ : A →ₐ[K] A) : A × A →ₗ[K] A × A where
  toFun p := (σ p.1, -σ p.2)
  map_add' p q := Prod.ext (map_add σ p.1 q.1) (by simp [map_add]; ring)
  map_smul' r p := Prod.ext (map_smul σ r p.1) (by simp [map_smul])

/-- Differential `d'(a, b) = (dA a + σ b * z, dA b)` sending `x = (0, 1) ↦ (z, 0)`. -/
def extDiff {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (σ : A →ₐ[K] A) (dA : A →ₗ[K] A) (z : A) : A × A →ₗ[K] A × A where
  toFun p := (dA p.1 + σ p.2 * z, dA p.2)
  map_add' p q := Prod.ext (by simp [map_add]; ring) (map_add dA p.2 q.2)
  map_smul' r p := Prod.ext (by simp [map_smul, Algebra.smul_mul_assoc]) (map_smul dA r p.2)

/-- Exterior relative Sullivan extension `(A ⊕ A·x, extMul, extSig, extDiff)` is a graded DGA iff
`dA z = 0`, obeys the exact universal property of attaching an odd generator with `dx = z`,
lifts cocycles across surjective acyclic DGA maps, and preserves `G`-equivariance. -/
theorem main : (∀ (K A : Type u) [CommRing K] [CommRing A] [Algebra K A] (σ : A →ₐ[K] A) (dA : A →ₗ[K] A), IsGradedDGA σ dA → ∀ z : A, σ z = z → (∀ p q r : A × A, extMul σ (extMul σ p q) r = extMul σ p (extMul σ q r)) ∧ (∀ p : A × A, extMul σ (1, 0) p = p ∧ extMul σ p (1, 0) = p) ∧ (∀ p : A × A, extSig σ (extSig σ p) = p) ∧ (∀ p q : A × A, extSig σ (extMul σ p q) = extMul σ (extSig σ p) (extSig σ q)) ∧ (∀ p : A × A, extDiff σ dA z (extSig σ p) = -extSig σ (extDiff σ dA z p)) ∧ (∀ p q : A × A, extDiff σ dA z (extMul σ p q) = extMul σ (extDiff σ dA z p) q + extMul σ (extSig σ p) (extDiff σ dA z q)) ∧ extDiff σ dA z (0, 1) = (z, 0) ∧ ((∀ p : A × A, extDiff σ dA z (extDiff σ dA z p) = 0) ↔ dA z = 0)) ∧ (∀ (K A B : Type u) [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (σA : A →ₐ[K] A) (dA : A →ₗ[K] A) (σB : B →ₐ[K] B) (dB : B →ₗ[K] B) (z : A) (f : A →ₐ[K] B), (∀ a b, dA (a * b) = dA a * b + σA a * dA b) → (∀ a, σB (f a) = f (σA a)) → (∀ a, dB (f a) = f (dA a)) → (∀ a b, dB (a * b) = dB a * b + σB a * dB b) → Nonempty ({g : A × A →ₗ[K] B // (∀ a, g (a, 0) = f a) ∧ (∀ p q, g (extMul σA p q) = g p * g q) ∧ (∀ p, g (extSig σA p) = σB (g p)) ∧ (∀ p, dB (g p) = g (extDiff σA dA z p))} ≃ {b : B // σB b = -b ∧ dB b = f z ∧ b * b = 0 ∧ ∀ a : A, b * f a = f (σA a) * b})) ∧ (∀ (K A B C : Type u) [CommRing K] [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] (dA : A →ₗ[K] A) (dB : B →ₗ[K] B) (dC : C →ₗ[K] C) (z : A), dA z = 0 → (∀ x, dB (dB x) = 0) → ∀ (p : B →ₐ[K] C) (f : A →ₐ[K] B) (c₀ : C), Function.Surjective p → (∀ x, dC (p x) = p (dB x)) → (∀ a, dB (f a) = f (dA a)) → dC c₀ = p (f z) → (∀ x : B, p x = 0 → dB x = 0 → ∃ y : B, p y = 0 ∧ dB y = x) → ∃ b : B, p b = c₀ ∧ dB b = f z) ∧ (∀ (K A G : Type u) [CommRing K] [CommRing A] [Algebra K A] [Group G] (σ : A →ₐ[K] A) (dA : A →ₗ[K] A) (ρ : G →* (A ≃ₐ[K] A)) (z : A), (∀ γ a, ρ γ (σ a) = σ (ρ γ a)) → (∀ γ a, ρ γ (dA a) = dA (ρ γ a)) → (∀ γ, ρ γ z = z) → ∀ (γ : G) (p q : A × A), (ρ γ p.1, ρ γ p.2) = (ρ γ p.1, ρ γ p.2) ∧ extMul σ (ρ γ p.1, ρ γ p.2) (ρ γ q.1, ρ γ q.2) = (ρ γ (extMul σ p q).1, ρ γ (extMul σ p q).2) ∧ extDiff σ dA z (ρ γ p.1, ρ γ p.2) = (ρ γ (extDiff σ dA z p).1, ρ γ (extDiff σ dA z p).2)) := by sorry

end OMA.S_mo_373819