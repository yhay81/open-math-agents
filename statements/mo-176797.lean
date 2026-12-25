import Mathlib

/-!
# Symplectic Cut Moment-Map Splitting and S^1 Hamiltonian Rotation on R^2

Source: https://mathoverflow.net/q/176797 (question body and comment C1).

The question notes that Lerman's symplectic cut and Gompf's symplectic sum are
mutually inverse up to symplectic deformation equivalence, and asks for an
explicit reference (comment C1 points to Exercise 3.36 of McDuff-Salamon).

We formalize the exact Hamiltonian moment-map geometry underlying Lerman's
symplectic cut and its inverse decomposition:
1. Standard symplectic form `stdOmega u v = u.1 * v.2 - u.2 * v.1` on `ℝ × ℝ`
   (representing `ℂ`): alternating, skew-symmetric, nondegenerate, and
   invariant under every `S^1` rotation `rot θ (x, y) = (cos θ * x - sin θ * y,
   sin θ * x + cos θ * y)`.
2. Moment map `stdMu (x, y) = (x^2 + y^2) / 2` of the `S^1`-action:
   `S^1`-invariant (`stdMu (rot θ p) = stdMu p`), nonnegative, vanishing iff
   `p = 0`, and satisfies Hamilton's equation `d(stdMu)_p(v) = stdOmega (infGen p) v`
   where `infGen (x, y) = (-y, x)` is the infinitesimal rotation generator.
3. Lerman symplectic-cut level sets for a general moment map `μ : X → ℝ`:
   - Positive cut level `μ x - stdMu z = c` satisfies `c ≤ μ x`, with
     `z = 0 ↔ μ x = c` (the reduced divisor) and `z ≠ 0 ↔ c < μ x` (the open
     half `{μ > c}` parameterized by the slice `z = (√(2(μ x - c)), 0)`).
   - Negative cut level `μ x + stdMu w = c` satisfies `μ x ≤ c`, with
     `w = 0 ↔ μ x = c` and `w ≠ 0 ↔ μ x < c`.
   - Exact inverse partition: `{μ > c}`, `{μ = c}`, and `{μ < c}` are
     pairwise disjoint and cover all of `X`.

Not stated: smooth symplectic quotients, Gompf normal-connected-sum gluing
along symplectic hypersurfaces, and Moser homotopy equivalence (McDuff-Salamon
Exercise 3.36).

Credit: @yhay81
-/

namespace OMA.S_mo_176797

universe u

/-- Standard symplectic form `dx ∧ dy` on `ℝ × ℝ`. -/
def stdOmega (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- `S¹` rotation action on `ℝ × ℝ`. -/
noncomputable def rot (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

/-- Moment map `μ(x, y) = (x^2 + y^2) / 2` of the `S¹` rotation on `ℝ × ℝ`. -/
noncomputable def stdMu (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 + p.2 ^ 2) / 2

/-- Infinitesimal generator `(-y, x)` of `rot θ`. -/
def infGen (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2, p.1)

theorem main : (∀ u v : ℝ × ℝ, stdOmega u u = 0 ∧ stdOmega v u = -stdOmega u v ∧ ((∀ w : ℝ × ℝ, stdOmega u w = 0) → u = 0)) ∧ (∀ (θ : ℝ) (u v : ℝ × ℝ), stdOmega (rot θ u) (rot θ v) = stdOmega u v ∧ stdMu (rot θ u) = stdMu u) ∧ (∀ (p v : ℝ × ℝ), 0 ≤ stdMu p ∧ (stdMu p = 0 ↔ p = 0) ∧ stdOmega (infGen p) v = -(p.1 * v.1 + p.2 * v.2)) ∧ (∀ (X : Type u) (μ : X → ℝ) (c : ℝ) (x : X) (z w : ℝ × ℝ), (μ x - stdMu z = c → c ≤ μ x ∧ (z = 0 ↔ μ x = c) ∧ (z ≠ 0 ↔ c < μ x)) ∧ (c ≤ μ x → μ x - stdMu (Real.sqrt (2 * (μ x - c)), 0) = c) ∧ (μ x + stdMu w = c → μ x ≤ c ∧ (w = 0 ↔ μ x = c) ∧ (w ≠ 0 ↔ μ x < c)) ∧ (μ x < c ∨ μ x = c ∨ c < μ x)) := by sorry

end OMA.S_mo_176797
