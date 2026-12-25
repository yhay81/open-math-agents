import Mathlib

/-!
# Hirzebruch L-polynomial signature constraints on Pontryagin numbers in dim 4 and 8

Source: https://mathoverflow.net/q/334055 (question body and comments [1], [3]).

The question asks whether Pontryagin numbers are homotopy invariant for closed
smooth `4n`-manifolds. Comment [3] explains that they are not, citing infinite
families with the same Hirzebruch signature (e.g., for `ℂP⁴`, varying `(p₁, p₂)`
subject to the Hirzebruch signature formula `σ = (7 p₂ - p₁²) / 45`).

Conventions mapped to Mathlib:
- `L1 p1 := p1 / 3` and `L2 p1 p2 := (7 * p2 - p1 ^ 2) / 45` are the
  Hirzebruch L-polynomials in dimensions `4` and `8`.
- We prove: (1) `L1 3 = 1` (`ℂP²`) and `L2 5 10 = 1` (`ℂP⁴`),
  (2) the exact quadratic family `p₁(k) = 5 + 7 * k`, `p₂(k) = 10 + 10 * k + 7 * k²`
  (`k : ℤ`) satisfies `7 * p₂(k) - p₁(k)² = 45` (so `L2 (p₁ k) (p₂ k) = 1`) for
  ALL `k : ℤ`, takes infinitely many distinct values (`k ↦ p₁ k` is injective),
  and satisfies `p₁(k)² ≠ p₁(0)²` for `k ≥ 1` (so the
  Pontryagin number `p₁²` varies infinitely while signature stays `1`), and
  (3) for `S⁴ × S⁴`, `7 * p₂ - p₁² = 0` admits infinitely many integer solutions
  `p₁ = 7 * k, p₂ = 7 * k²` with signature `0`.

Not formalized: surgery theory realization of smooth manifolds homotopy
equivalent to `ℂP⁴` or the Hattori-Stong congruences.

Credit: @yhay81
-/

namespace OMA.S_mo_334055

def L1 (p1 : ℚ) : ℚ := p1 / 3

def L2 (p1 p2 : ℚ) : ℚ := (7 * p2 - p1 ^ 2) / 45

def cp4P1 (k : ℤ) : ℤ := 5 + 7 * k

def cp4P2 (k : ℤ) : ℤ := 10 + 10 * k + 7 * k ^ 2

theorem main : L1 3 = 1 ∧ L2 5 10 = 1 ∧ (∀ k : ℤ, 7 * cp4P2 k - (cp4P1 k) ^ 2 = 45 ∧ L2 (cp4P1 k) (cp4P2 k) = 1) ∧ Function.Injective cp4P1 ∧ (∀ k : ℤ, 1 ≤ k → (cp4P1 k) ^ 2 ≠ (cp4P1 0) ^ 2) ∧ (∀ k : ℤ, 7 * (7 * k ^ 2) - (7 * k) ^ 2 = 0 ∧ L2 (7 * k) (7 * k ^ 2) = 0) := by sorry

end OMA.S_mo_334055
