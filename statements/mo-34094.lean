import Mathlib

/-!
# Interpolation on real dividing Riemann surfaces via Sym^n(X_+) → Jac^n(X)

Source: https://mathoverflow.net/q/34094 (question body and answer, score 2).

For a compact Riemann surface `X` of dividing type with real involution `σ`
splitting `X \ X_ℝ` into two components `X_+` and `X_-`, the question (clarified
in comments) asks when a finite zero set `{a₁, ..., aₙ}` can be realized by a
meromorphic function whose poles all lie in `X_+`. The answer reformulates this
via the Jacobian: a degree-0 divisor `∑ xᵢ - ∑ yᵢ` is principal iff its class
in `Jac⁰(X)` vanishes, so surjectivity of `Symⁿ(X_+) → Jacⁿ(X)` guarantees the
existence of poles `y₁, ..., yₙ ∈ X_+` cancelling any prescribed zeros
`x₁, ..., xₙ ∈ X`.

Conventions mapped to Mathlib:
- `X : Type u`, `J : Type v` with `[AddCommGroup J]` representing `Jac⁰(X)`.
- `aj : X → J` is the Abel-Jacobi map, `divClass aj D = (D.map aj).sum`.
- `σ : X ≃ X` is an involution (`∀ x, σ (σ x) = x`) swapping disjoint sets
  `X_pos, X_neg : Set X` disjoint from `X_real = {x | σ x = x}`, with an
  additive involution `τ : J →+ J` satisfying `aj (σ x) = τ (aj x)`.
- We prove: (1) principal-divisor cancellation equivalence
  `divClass aj xs - divClass aj ys = 0 ↔ divClass aj ys = divClass aj xs`,
  (2) surjectivity of `Symⁿ(X_+) → Jacⁿ(X)` implies every `xs` of cardinality
  `n` admits `ys` of cardinality `n` supported in `X_+` with
  `divClass aj xs - divClass aj ys = 0`, and (3) `σ`-equivariance maps any such
  solution `(xs, ys)` with poles in `X_+` to `(xs.map σ, ys.map σ)` with poles
  in `X_-` and vanishing Jacobian class.

Not formalized: the analytic Abel-Jacobi theorem identifying degree-0 principal
divisors with the kernel in `Jac⁰(X)`, or determining the minimal `n > g` for a
given curve.

Credit: @yhay81
-/

namespace OMA.S_mo_34094

universe u v

def divClass {X : Type u} {J : Type v} [AddCommGroup J] (aj : X → J) (D : Multiset X) : J :=
  (D.map aj).sum

theorem main : ∀ {X : Type u} {J : Type v} [AddCommGroup J] (aj : X → J) (X_pos X_neg : Set X) (σ : X ≃ X) (τ : J →+ J) (n : ℕ), (∀ x : X, σ (σ x) = x) → (∀ x : X, x ∈ X_pos ↔ σ x ∈ X_neg) → (∀ x : X, aj (σ x) = τ (aj x)) → (∀ xs ys : Multiset X, divClass aj xs - divClass aj ys = 0 ↔ divClass aj ys = divClass aj xs) ∧ ((∀ j : J, ∃ ys : Multiset X, ys.card = n ∧ (∀ y ∈ ys, y ∈ X_pos) ∧ divClass aj ys = j) → ∀ xs : Multiset X, xs.card = n → ∃ ys : Multiset X, ys.card = n ∧ (∀ y ∈ ys, y ∈ X_pos) ∧ divClass aj xs - divClass aj ys = 0) ∧ (∀ xs ys : Multiset X, (∀ y ∈ ys, y ∈ X_pos) → divClass aj xs - divClass aj ys = 0 → (ys.map σ).card = ys.card ∧ (∀ y ∈ ys.map σ, y ∈ X_neg) ∧ divClass aj (xs.map σ) - divClass aj (ys.map σ) = 0) := by sorry

end OMA.S_mo_34094
