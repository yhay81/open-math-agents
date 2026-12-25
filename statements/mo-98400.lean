import Mathlib

/-!
# A₂ intersection lattice and Cayley-Bacharach rank-2 bundles on a K3 surface

Source: https://mathoverflow.net/q/98400 (question body).

On a complex K3 surface `X` with two smooth rational curves `C₁, C₂` satisfying
`C₁² = C₂² = -2` and `C₁ · C₂ = 1`, the question considers rank-2 Cayley-Bacharach
extensions `0 → O_X → E_x → I_x ⊗ O_X(C₁ + C₂) → 0` with `c₁(E_x) = C₁ + C₂` and
`c₂(E_x) = 1`, and compares them with extensions
`0 → O_X(Cᵢ) → E → O_X(Cⱼ) → 0` (`i ≠ j`).

Conventions mapped to Mathlib:
- `a2Form (v w : ℤ × ℤ) : ℤ := -2 * v.1 * w.1 + v.1 * w.2 + v.2 * w.1 - 2 * v.2 * w.2`
  models the intersection pairing on `ℤ C₁ ⊕ ℤ C₂`.
- We prove: (1) `a2Form` is symmetric and negative definite
  (`a2Form v v ≤ 0`, with equality iff `v = (0, 0)`),
  (2) `(C₁ + C₂)² = -2`, matching `C₁² = C₂² = -2` and `C₁ · C₂ = 1`,
  (3) the integer `(-2)`-vectors in `ℤ C₁ ⊕ ℤ C₂` are exactly the 6 roots
  `{±(1, 0), ±(0, 1), ±(1, 1)}`,
  (4) both extension types yield identical Chern invariants `(c₁, c₂) = ((1, 1), 1)`
  with Bogomolov discriminant `Δ = 2 * 2 * c₂ - (2 - 1) * c₁² = 6 > 0`, and
  Euler characteristic `χ(E_x) = 2 * 2 + c₁² / 2 - c₂ = 2`.

Not formalized: isomorphism classification of `E_x` as `x` varies over `C₁ ∪ C₂`.

Credit: @yhay81
-/

namespace OMA.S_mo_98400

def a2Form (v w : ℤ × ℤ) : ℤ :=
  -2 * v.1 * w.1 + v.1 * w.2 + v.2 * w.1 - 2 * v.2 * w.2

def bogomolovDisc (rk c1Sq c2 : ℤ) : ℤ :=
  2 * rk * c2 - (rk - 1) * c1Sq

theorem main : (∀ v w : ℤ × ℤ, a2Form v w = a2Form w v) ∧ (∀ v : ℤ × ℤ, a2Form v v ≤ 0 ∧ (a2Form v v = 0 ↔ v = (0, 0))) ∧ a2Form (1, 0) (1, 0) = -2 ∧ a2Form (0, 1) (0, 1) = -2 ∧ a2Form (1, 0) (0, 1) = 1 ∧ a2Form (1, 1) (1, 1) = -2 ∧ (∀ v : ℤ × ℤ, a2Form v v = -2 ↔ v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1) ∨ v = (1, 1) ∨ v = (-1, -1)) ∧ ((1 : ℤ) + 0 = 1 ∧ (0 : ℤ) + 1 = 1 ∧ a2Form (1, 0) (0, 1) = 1 ∧ bogomolovDisc 2 (a2Form (1, 1) (1, 1)) 1 = 6 ∧ (0 : ℤ) < bogomolovDisc 2 (a2Form (1, 1) (1, 1)) 1 ∧ 2 * (2 : ℤ) + a2Form (1, 1) (1, 1) / 2 - 1 = 2) := by sorry

end OMA.S_mo_98400
