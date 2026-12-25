import Mathlib

/-!
# Weyl Algebra Commutation Relations, Bernstein Filtration, and Holonomic Dimension

Source: https://mathoverflow.net/q/102995 (question body and comments).

The question discusses six-functor formalisms for derived categories of
holonomic `D`-modules on smooth complex varieties (not assumed
quasi-projective).

We formalize the foundational algebra of the Weyl algebra `A_1` acting on
`R[X]` and the Bernstein-filtration / holonomic-dimension arithmetic in `n`
dimensions:
1. Canonical `A_1`-representation on `Polynomial R` over any commutative ring
   `R`: define `xOp p = X * p` and `dOp p = p.derivative` as `R`-linear
   endomorphisms. They satisfy the exact Weyl commutation relation
   `dOp.comp xOp - xOp.comp dOp = LinearMap.id`, and by induction for every
   `k : ℕ`, `dOp (X^k * p) - X^k * dOp p = (k : R) • (X^(k - 1) * p)`.
2. Commutator Leibniz rule: for any `A, B, C : Module.End R M`,
   `[A, B * C] = [A, B] * C + B * [A, C]` (in particular `[dOp, xOp^k]` is a
   derivation in `xOp`).
3. Bernstein filtration growth identity: the dimension `bernDim n k =
   Nat.choose (2 * n + k) (2 * n)` of degree-`≤ k` Weyl operators satisfies
   `bernDim n (k + 1) - bernDim n k = Nat.choose (2 * n + k) (2 * n - 1)` for
   `n ≥ 1` (exact Pascal/Hilbert-difference formula).
4. Bernstein inequality and holonomic-dimension additivity under products:
   if `n₁ ≤ d₁`, `n₂ ≤ d₂`, then `n₁ + n₂ ≤ d₁ + d₂`, and equality
   `d₁ + d₂ = n₁ + n₂` holds iff both factors are holonomic (`d₁ = n₁ ∧ d₂ = n₂`).

Not stated: derived categories of `D`-modules on non-quasi-projective smooth
varieties, six-functor formalism, and the Riemann-Hilbert correspondence.

Credit: @yhay81
-/

namespace OMA.S_mo_102995

universe u

/-- Multiplication by `X` as an `R`-linear operator on `Polynomial R`. -/
noncomputable def xOp (R : Type u) [CommRing R] : Module.End R (Polynomial R) where
  toFun p := Polynomial.X * p
  map_add' p q := mul_add _ _ _
  map_smul' r p := by simp [mul_left_comm]

/-- Formal differentiation as an `R`-linear operator on `Polynomial R`. -/
noncomputable def dOp (R : Type u) [CommRing R] : Module.End R (Polynomial R) where
  toFun p := Polynomial.derivative p
  map_add' p q := map_add _ _ _
  map_smul' r p := by simp

/-- Dimension `C(2n + k, 2n)` of the `k`-th Bernstein filtration piece `F_k(A_n)`. -/
def bernDim (n k : ℕ) : ℕ :=
  Nat.choose (2 * n + k) (2 * n)

theorem main : (∀ (R : Type u) [CommRing R], (dOp R).comp (xOp R) - (xOp R).comp (dOp R) = LinearMap.id ∧ ∀ (k : ℕ) (p : Polynomial R), dOp R (Polynomial.X ^ k * p) - Polynomial.X ^ k * dOp R p = (k : R) • (Polynomial.X ^ (k - 1) * p)) ∧ (∀ (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (A B C : Module.End R M), A * (B * C) - (B * C) * A = (A * B - B * A) * C + B * (A * C - C * A)) ∧ (∀ n k : ℕ, 1 ≤ n → bernDim n (k + 1) = bernDim n k + Nat.choose (2 * n + k) (2 * n - 1)) ∧ (∀ n₁ n₂ d₁ d₂ : ℕ, n₁ ≤ d₁ → n₂ ≤ d₂ → n₁ + n₂ ≤ d₁ + d₂ ∧ (d₁ + d₂ = n₁ + n₂ ↔ d₁ = n₁ ∧ d₂ = n₂)) := by sorry

end OMA.S_mo_102995
