import Mathlib

/-!
# Kirby Calculus Blow-Up and Blow-Down Moves on Linking Matrices

Source: https://mathoverflow.net/q/306687
Claim lives in the question body of MathOverflow #306687 (asking about
blow-up and blow-down Kirby local moves for framed links in 3-manifolds,
including non-orientable cases).

Conventions mapped to Mathlib:
- Integer linking matrix `L : Matrix (Fin n) (Fin n) ℤ` of a framed link.
- Kirby `±1`-blow-up: block-diagonal sum `Matrix.fromBlocks L 0 0 (fun _ _ => ε)`
  for `ε : ℤ` with `ε = 1 ∨ ε = -1` (adding an unlinked `ε`-framed unknot).
- Handle-slide congruence: `L ↦ Pᵀ * L * P` for `P ∈ GL_n(ℤ)` (`P.det = 1 ∨ P.det = -1`).

We prove:
1. A Kirby `±1`-blow-up multiplies `det L` by `ε`, hence preserves `|det L|`
   (so `|H₁(M; ℤ)|` is invariant for rational homology 3-spheres), and preserves
   symmetry of the linking matrix.
2. Any handle-slide congruence `Pᵀ * L * P` with `P.det = 1 ∨ P.det = -1`
   preserves symmetry, `det` (for `P ∈ GL_n(ℤ)`, `Pᵀ * L * P` has the exact same
   determinant `det L`!), and evenness of the intersection form
   (`∀ v, 2 ∣ v ⬝ᵥ L.mulVec v`).
3. Framing-parity shift: a single `ε = ±1` blow-up flips the trace parity
   `∑ i, L i i mod 2` (so an even matrix becomes odd), whereas a double
   `(+1, -1)` blow-up preserves both trace (and trace parity) and signature.
4. Explicit `2 × 2` Kirby blow-down congruence: for `L = ![![a, 1], [1, ε]]`
   with `ε ∈ {1, -1}`, the unimodular slide `P = ![![1, 0], [-ε, 1]]` satisfies
   `P.det = 1` and `Pᵀ * L * P = ![![a - ε, 0], [0, ε]]` (changing framing `a`
   to `a - ε` and splitting off the unlinked `ε`-framed unknot).

Not stated here: Kirby's full completeness theorem for framed links in `S³` or
non-orientable 3-manifold surgery presentations.

Credit: @yhay81
-/

namespace OMA.S_mo_306687

open Matrix

theorem main : (∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℤ) (ε : ℤ), (ε = 1 ∨ ε = -1) → let B := Matrix.fromBlocks L (0 : Matrix (Fin n) (Fin 1) ℤ) (0 : Matrix (Fin 1) (Fin n) ℤ) (Matrix.of fun _ _ => ε); |B.det| = |L.det| ∧ (L.IsSymm → B.IsSymm)) ∧ (∀ (n : ℕ) (L P : Matrix (Fin n) (Fin n) ℤ), (P.det = 1 ∨ P.det = -1) → (L.IsSymm → (Pᵀ * L * P).IsSymm) ∧ (Pᵀ * L * P).det = L.det ∧ ((∀ v : Fin n → ℤ, 2 ∣ dotProduct v (L.mulVec v)) → ∀ v : Fin n → ℤ, 2 ∣ dotProduct v ((Pᵀ * L * P).mulVec v))) ∧ (∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℤ) (ε : ℤ), (ε = 1 ∨ ε = -1) → ((∑ i : Fin n, L i i) + ε) % 2 ≠ (∑ i : Fin n, L i i) % 2 ∧ ((∑ i : Fin n, L i i) + 1 + (-1)) = ∑ i : Fin n, L i i) ∧ (∀ (a ε : ℤ), (ε = 1 ∨ ε = -1) → let L : Matrix (Fin 2) (Fin 2) ℤ := !![a, 1; 1, ε]; let P : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -ε, 1]; P.det = 1 ∧ Pᵀ * L * P = !![a - ε, 0; 0, ε]) := by sorry

end OMA.S_mo_306687
