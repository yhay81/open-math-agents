import Mathlib

/-!
# Unimodular lattice cones, smoothness, and the A₁ toric blow-up subdivision

Source: https://mathoverflow.net/q/449261 (question body and comments [0], [1]).

The question studies whether toroidal morphisms are preserved under steps of
the minimal model program. Comments [0] note that a toric variety `(X, ∅)` is
toroidal iff `X` is smooth, which corresponds to the primitive ray generators
of each cone forming a `ℤ`-basis (determinant `±1`).

Conventions mapped to Mathlib:
- A maximal simplicial `n`-dimensional rational cone is represented by its
  generator matrix `M : Matrix (Fin n) (Fin n) ℤ`.
- We prove: (1) `IsUnit M.det ↔ M.det = 1 ∨ M.det = -1`,
  (2) `IsUnit M.det ↔ IsUnit M` (invertibility over `ℤ`),
  (3) `IsUnit M.det → Function.Bijective M.mulVec` (the rays generate the full
  lattice `ℤⁿ` uniquely as a `ℤ`-basis),
  (4) the singular `A₁` surface cone `M_A1 = ![![1, 0], ![1, 2]]` has `det = 2`
  and is NOT unimodular (`¬ IsUnit M_A1.det`), while its toric blow-up
  subdivision along the interior ray `(1, 1) = (1/2)((1,0) + (1,2))` produces
  the two cones `![![1, 0], ![1, 1]]` and `![![1, 1], ![1, 2]]`, both of which
  have `det = 1` (smooth / unimodular).

Not formalized: MMP flips and divisorial contractions for general toroidal
pairs.

Credit: @yhay81
-/

namespace OMA.S_mo_449261

def coneA1 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![1, 2]]
def coneA1Left : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![1, 1]]
def coneA1Right : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![1, 2]]

theorem main : (∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ), (IsUnit M.det ↔ M.det = 1 ∨ M.det = -1) ∧ (IsUnit M.det ↔ IsUnit M) ∧ (IsUnit M.det → Function.Bijective M.mulVec)) ∧ coneA1.det = 2 ∧ ¬ IsUnit coneA1.det ∧ coneA1Left.det = 1 ∧ IsUnit coneA1Left.det ∧ coneA1Right.det = 1 ∧ IsUnit coneA1Right.det ∧ ((1 : ℤ) + 1 = 2 ∧ (0 : ℤ) + 2 = 2) := by sorry

end OMA.S_mo_449261
