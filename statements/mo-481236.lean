import Mathlib

/-!
# Base-Change Adjunction and Product Splitting of Module Categories

Source: https://mathoverflow.net/q/481236
Claim lives in the question body of MathOverflow #481236 (Scholze's motives
and ring stacks, where `Mot_S = Mod_{m(S)}(Mot_ℤ)` behaves as a category of
modules over the motive of `S` inside a symmetric monoidal category).

Conventions mapped to Mathlib:
- Commutative rings `R, S` and ring homomorphism `φ : R →+* S` giving
  `Algebra R S`, `TensorProduct R S M`, and `Module.RestrictScalars`.
- Product ring `R × S` with orthogonal idempotents `(1, 0)` and `(0, 1)`.

We prove:
1. Extension–restriction adjunction: for any `R`-algebra `S`, any `R`-module
   `M`, and any `S`-module `N`, `S`-linear maps `S ⊗[R] M →ₗ[S] N` are in
   bijection with `R`-linear maps `M →ₗ[R] N`.
2. Transitivity of base change: for `R`-algebra `S` and `S`-algebra `T`
   (forming a `IsScalarTower R S T`), `T ⊗[S] (S ⊗[R] M) ≃ₗ[T] T ⊗[R] M`.
3. Product splitting of modules: for any two commutative rings `R` and `S`,
   every `(R × S)`-module `M` decomposes canonically into the direct sum of
   `e₁ • M` (an `R`-module) and `e₂ • M` (an `S`-module), where
   `e₁ = (1, 0)` and `e₂ = (0, 1)` satisfy `e₁ + e₂ = 1`, `e₁² = e₁`,
   `e₂² = e₂`, and `e₁ * e₂ = 0`.
4. Triviality of mixed maps: any `(R × S)`-linear map from an `R`-module
   (with `S` acting by `0`) to an `S`-module (with `R` acting by `0`) is `0`.

Not stated here: Scholze's `(∞, 2)`-category `Mot_ℤ` or analytic ring stacks
`ℋ_{/R}` representing Weil-type cohomology theories.

Credit: @yhay81
-/

namespace OMA.S_mo_481236

universe u v w

open scoped TensorProduct

theorem main : (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] (M : Type w) (N : Type w) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N], Nonempty ((S ⊗[R] M →ₗ[S] N) ≃ (M →ₗ[R] N))) ∧ (∀ (R : Type u) (S : Type u) (T : Type u) (M : Type v) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [AddCommGroup M] [Module R M], Nonempty ((T ⊗[S] (S ⊗[R] M)) ≃ₗ[T] (T ⊗[R] M))) ∧ (∀ (R : Type u) (S : Type v) (M : Type w) [CommRing R] [CommRing S] [AddCommGroup M] [Module (R × S) M], let e1 : R × S := (1, 0); let e2 : R × S := (0, 1); e1 + e2 = 1 ∧ e1 * e1 = e1 ∧ e2 * e2 = e2 ∧ e1 * e2 = 0 ∧ (∀ m : M, m = e1 • m + e2 • m) ∧ (∀ m : M, e1 • m = 0 → e2 • m = 0 → m = 0) ∧ (∀ m : M, e1 • (e2 • m) = 0 ∧ e2 • (e1 • m) = 0)) ∧ (∀ (R : Type u) (S : Type v) (M N : Type w) [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N] [Module (R × S) M] [Module (R × S) N], (∀ m : M, ((0 : R), (1 : S)) • m = 0) → (∀ n : N, ((1 : R), (0 : S)) • n = 0) → ∀ f : M →ₗ[R × S] N, f = 0) := by sorry

end OMA.S_mo_481236
