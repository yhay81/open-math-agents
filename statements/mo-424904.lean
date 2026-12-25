/-
Gelfand–Graev open-orbit decomposition of M_{4,2}(ℂ) under SL(4, ℝ): invariant reality, strata, and GL⁺/GL⁻ action

Source: https://mathoverflow.net/questions/424904
Asking about Remark 1.2.2.(b) in Birgit Speh (Invent. Math. 71, 1983) comparing
the Speh representations I(k) with Gelfand–Graev's construction for SL(4, ℝ)
from the decomposition of complex matrices Z into two open orbits Z⁺, Z⁻ and
a lower-dimensional boundary Z⁰.

We formalize the exact SL(4, ℝ) / GL(4, ℝ) invariant determinant separating
Z⁺, Z⁻, and Z⁰ on M_{4,2}(ℂ):
Given Z : Matrix (Fin 4) (Fin 2) ℂ, form the 4×4 matrix
  pairConj Z = [Z, Z̄] (columns 0,1 = Z; columns 2,3 = entrywise complex conjugate Z̄).
1. Exact reality of the invariant:
   For ALL Z : Matrix (Fin 4) (Fin 2) ℂ, (pairConj Z).det.im = 0
   (swapping the two 2-column blocks is an even permutation of sign (-1)² = +1,
    so conj (det [Z, Z̄]) = det [Z, Z̄])!
2. Exact GL(4, ℝ) equivariance and SL(4, ℝ) invariance:
   For ALL g : Matrix (Fin 4) (Fin 4) ℝ and Z : Matrix (Fin 4) (Fin 2) ℂ,
     pairConj (g.map Complex.ofReal * Z) = g.map Complex.ofReal * pairConj Z,
   hence (pairConj (g.map Complex.ofReal * Z)).det.re = g.det * (pairConj Z).det.re!
   Therefore:
   - SL(4, ℝ) (g.det = 1) leaves (pairConj Z).det.re invariant;
   - GL⁺(4, ℝ) (g.det > 0) preserves all three disjoint strata
     Z⁺ = {Z | det.re > 0}, Z⁻ = {Z | det.re < 0}, Z⁰ = {Z | det.re = 0};
   - GL⁻(4, ℝ) (g.det < 0) swaps Z⁺ and Z⁻ while preserving Z⁰!
3. Exact nonemptiness of Z⁺, Z⁻, and the boundary Z⁰ (with continuous path):
   The 1-parameter family Z(t) = !![1, 0; 0, 1; i, 0; 0, t*i] satisfies
   (pairConj (Z t)).det.re = -4 * t, witnessing Z⁺ (t = -1), Z⁰ (t = 0), and Z⁻ (t = 1)!
4. General n×n parity law:
   For any n : ℕ and Z : Matrix (Fin (2 * n)) (Fin n) ℂ, swapping the two
   n-column blocks multiplies det [Z, Z̄] by (-1)^n (so det is real for even n
   like SL(4, ℝ) and purely imaginary for odd n like SL(2, ℝ)!)!

Not formalized: unitarity or (g, K)-cohomology equivalence between the Speh
representations I(k) and Gelfand–Graev's L²(Z⁺) / L²(Z⁻) models.

Conventions: Explicit Fin 4 / Fin 2 matrices over ℂ and ℝ in Mathlib.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_424904

/-- The 4×4 matrix [Z, Z̄] associated to Z : Matrix (Fin 4) (Fin 2) ℂ. -/
def pairConj (Z : Matrix (Fin 4) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun (i j : Fin 4) =>
    if h : j.1 < 2 then Z i ⟨j.1, h⟩ else star (Z i ⟨j.1 - 2, by omega⟩)

/-- The 2n×2n matrix [Z, Z̄] associated to Z : Matrix (Fin (2 * n)) (Fin n) ℂ. -/
def pairConjGen (n : ℕ) (Z : Matrix (Fin (2 * n)) (Fin n) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  Matrix.of fun i j =>
    if h : j.1 < n then Z i ⟨j.1, h⟩ else star (Z i ⟨j.1 - n, by omega⟩)

/-- Explicit 1-parameter family crossing Z⁺ (t<0), Z⁰ (t=0), and Z⁻ (t>0). -/
def familyZ (t : ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun (i : Fin 4) (j : Fin 2) =>
    match i, j with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 0 => Complex.I
    | 3, 1 => (t : ℂ) * Complex.I
    | _, _ => 0

theorem main : (∀ (n : ℕ) (Z : Matrix (Fin (2 * n)) (Fin n) ℂ), star (pairConjGen n Z).det = (-1 : ℂ) ^ n * (pairConjGen n Z).det) ∧ (∀ (Z : Matrix (Fin 4) (Fin 2) ℂ), (pairConj Z).det.im = 0) ∧ (∀ (g : Matrix (Fin 4) (Fin 4) ℝ) (Z : Matrix (Fin 4) (Fin 2) ℂ), (pairConj (g.map Complex.ofReal * Z)).det.re = g.det * (pairConj Z).det.re) ∧ (∀ (t : ℝ), (pairConj (familyZ t)).det.re = -4 * t) := by sorry

end OMA.S_mo_424904
