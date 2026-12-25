import Mathlib

/-!
# Stabilization of Morse Functions by Nondegenerate Quadratic Forms

Source: https://mathoverflow.net/q/176956 (question body).

The question studies parametrized Morse theory on a submersion `π : M → B` and
defines stabilization by crossing `M` with `ℝ^n` and replacing `f` by `f + q`,
where `q` is a nondegenerate quadratic form on `ℝ^n`.

We formalize the exact analytic and algebraic effect of stabilizing a Morse
function `f : (Fin m → ℝ) → ℝ` by the diagonal nondegenerate quadratic form
`q(y) = ∑_{i : Fin n} s_i * y_i^2` (`∀ i, s i ≠ 0`):
1. Critical-point bijection: `(x, y)` satisfies the stabilized critical-point
   equations `(∀ j, df j = 0) ∧ (∀ i, 2 * s i * y i = 0)` iff
   `(∀ j, df j = 0) ∧ y = 0` (the fiber derivative `HasDerivAt` of `q` at `y`
   in coordinate `i` equals `2 * s i * y i`).
2. Block-diagonal Hessian determinant factorization:
   `det (Matrix.fromBlocks H 0 0 (Matrix.diagonal (fun i => 2 * s i))) =
   H.det * ∏ i : Fin n, (2 * s i)`, so the stabilized Hessian is nondegenerate
   iff `H` is nondegenerate!
3. Exact Morse-index shift: adding `k` negative signs shifts the index of every
   critical point by `k` (counting negative diagonal entries in `s`), and
   shifts the Morse Euler characteristic by `(-1)^k` (preserving it identically
   whenever `k` is even, and in particular for positive-definite stabilization
   `k = 0`).
4. Double stabilization additivity: stabilizing by `q₁` of signature `(p₁, k₁)`
   and then `q₂` of signature `(p₂, k₂)` shifts the index by `k₁ + k₂`.

Not stated: parametrized stable homotopy theory, Serre spectral sequence for
fiberwise Morse homology, and parametrized handle cancellations over closed
bases `B`.

Credit: @yhay81
-/

namespace OMA.S_mo_176956

/-- Stabilized diagonal quadratic form `q(y) = ∑ s_i y_i^2` on `Fin n → ℝ`. -/
def diagQuad {n : ℕ} (s y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, s i * y i ^ 2

/-- Number of negative diagonal entries (Morse index of `diagQuad s`). -/
noncomputable def negIndex {n : ℕ} (s : Fin n → ℝ) : ℕ := by
  classical exact (Finset.univ.filter (fun i : Fin n => s i < 0)).card

theorem main : (∀ (n : ℕ) (s y : Fin n → ℝ) (i : Fin n), (∀ j, s j ≠ 0) → HasDerivAt (fun t : ℝ => diagQuad s (Function.update y i t)) (2 * s i * y i) (y i)) ∧ (∀ (n : ℕ) (s y : Fin n → ℝ), (∀ j, s j ≠ 0) → ((∀ i, 2 * s i * y i = 0) ↔ y = 0)) ∧ (∀ (m n : ℕ) (H : Matrix (Fin m) (Fin m) ℝ) (s : Fin n → ℝ), (Matrix.fromBlocks H 0 0 (Matrix.diagonal (fun i => 2 * s i))).det = H.det * ∏ i : Fin n, (2 * s i) ∧ ((∀ j, s j ≠ 0) → ((Matrix.fromBlocks H 0 0 (Matrix.diagonal (fun i => 2 * s i))).det ≠ 0 ↔ H.det ≠ 0))) ∧ (∀ (n₁ n₂ : ℕ) (s₁ : Fin n₁ → ℝ) (s₂ : Fin n₂ → ℝ), negIndex (Sum.elim s₁ s₂ ∘ finSumFinEquiv.symm) = negIndex s₁ + negIndex s₂) ∧ (∀ (k : ℕ) (r : ℕ) (c : Fin r → ℤ), (∑ i : Fin r, (-1 : ℤ) ^ (i.val + k) * c i) = (-1 : ℤ) ^ k * ∑ i : Fin r, (-1 : ℤ) ^ i.val * c i ∧ (Even k → (∑ i : Fin r, (-1 : ℤ) ^ (i.val + k) * c i) = ∑ i : Fin r, (-1 : ℤ) ^ i.val * c i)) := by sorry

end OMA.S_mo_176956
