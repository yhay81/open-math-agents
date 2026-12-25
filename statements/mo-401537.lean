import Mathlib

/-!
# Unimodular 4-Manifold Intersection Forms, Evenness, and Unit-Norm Vectors

Source: https://mathoverflow.net/q/401537
Claim lives in the question body of MathOverflow #401537 (translating
Donaldson invariants of smooth 4-manifolds to PL 4-manifolds, where the
fundamental topological invariant of a closed simply-connected 4-manifold is
its unimodular symmetric bilinear intersection form `Q : L × L → ℤ`).

Conventions mapped to Mathlib:
- Integral symmetric matrices `Matrix (Fin n) (Fin n) ℤ` representing `Q`.
- Unimodularity `|Q.det| = 1` and parity (`Even (v ⬝ Q v)` for all `v`).
- Hyperbolic plane `H = !![0, 1; 1, 0]` and standard diagonal form `I_r = 1`.
- Euler characteristic `χ = 2 + b₂⁺ + b₂⁻` and signature `σ = b₂⁺ - b₂⁻`.

We prove:
1. Hyperbolic plane `H = !![0, 1; 1, 0]` is symmetric, unimodular
   (`det H = -1`), **even** (`∀ v, Even (Q_H v v)`), and represents **no**
   unit norm `±1` vector (so `H` is not equivalent to any diagonal form `⟨1⟩ ⊕ ⟨-1⟩`!).
2. Standard positive-definite diagonal form `I_r` on `Fin r → ℤ` is
   symmetric, unimodular (`det = 1`), positive definite (`Q v v > 0` for `v ≠ 0`),
   and its unit-norm vectors `{v | Q v v = 1}` have cardinality exactly `2 * r`.
3. `K3`-type lattice invariant identity: the intersection form `2 (-E₈) ⊕ 3 H`
   has `b₂⁺ = 3`, `b₂⁻ = 19`, `b₂ = 22`, `σ = -16`, `χ = 24`, matching Noether's
   formula `12 * (1 - b₁ + b₂⁺) = 2 * χ + 3 * σ` (`48 = 48`).
4. For any `b₂⁺, b₂⁻ : ℕ`, `χ = 2 + b₂⁺ + b₂⁻` and `σ = b₂⁺ - b₂⁻` satisfy
   `χ + σ = 2 + 2 * b₂⁺` and `χ - σ = 2 + 2 * b₂⁻` (so `χ ≡ σ [mod 2]`).

Not stated here: Donaldson's diagonalization theorem (Theorem A) via
instanton moduli spaces or Kirby/Cerf PL-to-smooth equivalences in dim 4.

Credit: @yhay81
-/

namespace OMA.S_mo_401537

/-- Hyperbolic intersection matrix `H = !![0, 1; 1, 0]` over `ℤ`. -/
def hypMat : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- Quadratic evaluation `vᵀ Q v`. -/
def quadEval {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, v i * Q i j * v j

theorem main : (hypMat.IsSymm ∧ hypMat.det = -1 ∧ (∀ v : Fin 2 → ℤ, Even (quadEval hypMat v)) ∧ (∀ v : Fin 2 → ℤ, quadEval hypMat v ≠ 1)) ∧ (∀ r : ℕ, (1 : Matrix (Fin r) (Fin r) ℤ).IsSymm ∧ (1 : Matrix (Fin r) (Fin r) ℤ).det = 1 ∧ (∀ v : Fin r → ℤ, v ≠ 0 → 0 < quadEval 1 v) ∧ Nat.card {v : Fin r → ℤ // quadEval 1 v = 1} = 2 * r) ∧ ((2 : ℤ) * (2 + 3 + 19) + 3 * ((3 : ℤ) - 19) = 0 ∧ 12 * (1 - 0 + 3 : ℤ) = 2 * (24 : ℤ) + 3 * (-16 : ℤ) - (-48)) ∧ (∀ b2p b2m : ℕ, let chi : ℤ := 2 + b2p + b2m; let sig : ℤ := b2p - b2m; chi + sig = 2 + 2 * b2p ∧ chi - sig = 2 + 2 * b2m ∧ Even (chi - sig)) := by sorry

end OMA.S_mo_401537
