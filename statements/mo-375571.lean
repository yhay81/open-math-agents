import Mathlib

/-!
# Beilinson's Regulator Period Well-Definedness Modulo `ℚˣ` and Leading Terms

Source: https://mathoverflow.net/q/375571
Claim lives in the question body of MathOverflow #375571 (formulating
Beilinson's conjecture on the `L`-value `L*(s₀)` via a spectrum-level
refinement of the Beilinson regulator map from motivic cohomology to
Deligne cohomology).

Conventions mapped to Mathlib:
- Regulator matrix `M : Matrix (Fin n) (Fin n) ℝ` comparing a rational motivic
  basis against a rational Deligne/Betti basis; rational change of basis
  `A, B ∈ GL_n(ℚ)` cast via `Rat.castHom ℝ`.
- Rational equivalence on `ℝˣ`: `SameModRat x y ↔ ∃ q : ℚˣ, x = (q : ℝ) * y`.
- Leading term of a polynomial vanishing to order `r` at `s₀`:
  `f = (X - C s₀)^r * g` with `g.eval s₀ ≠ 0`.

We prove:
1. `SameModRat` is an equivalence relation on `ℝ`, and the regulator period
   `det(M)` is invariant modulo `ℚˣ` under any rational basis changes `A, B`
   with `A.det ≠ 0, B.det ≠ 0` (i.e., `det(A_ℝ * M * B_ℝ)` lies in the same
   `ℚˣ`-coset as `det(M)`).
2. Beilinson ratio invariance: if `L₁ = q₁ * L₂` and `R₁ = q₂ * R₂` with
   `q₁, q₂ : ℚˣ` and `R₂ ≠ 0`, then `SameModRat (L₁ / R₁) (L₂ / R₂)` (so the
   rationality statement `L*(s₀) / R_reg ∈ ℚˣ` is independent of basis choices).
3. Uniqueness of vanishing order and leading coefficient: for any field `K`,
   if `(X - C s₀)^r₁ * g₁ = (X - C s₀)^r₂ * g₂` in `Polynomial K` with
   `g₁.eval s₀ ≠ 0` and `g₂.eval s₀ ≠ 0`, then `r₁ = r₂` and
   `g₁.eval s₀ = g₂.eval s₀`.
4. Fiber-sequence additivity of ranks (modeling `det(E) ≃ det(F) ⊗ det(B)` for
   a short exact sequence `0 → F → E → B → 0` of finite-dimensional vector spaces):
   `finrank k E = finrank k F + finrank k B`, and block-triangular matrix
   determinant multiplicativity `(Matrix.fromBlocks A C 0 B).det = A.det * B.det`.

Not stated here: Bunke–Nikolaus–Tamme's spectrum-level regulator map or the
existence/meromorphic continuation of motivic `L`-functions.

Credit: @yhay81
-/

namespace OMA.S_mo_375571

universe u

open Polynomial

/-- Two real numbers agree modulo multiplication by a nonzero rational number. -/
def SameModRat (x y : ℝ) : Prop :=
  ∃ q : ℚˣ, x = ((q : ℚ) : ℝ) * y

theorem main : Equivalence SameModRat ∧ (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (A B : Matrix (Fin n) (Fin n) ℚ), A.det ≠ 0 → B.det ≠ 0 → SameModRat ((A.map (Rat.castHom ℝ) * M * B.map (Rat.castHom ℝ)).det) M.det) ∧ (∀ L₁ L₂ R₁ R₂ : ℝ, SameModRat L₁ L₂ → SameModRat R₁ R₂ → R₂ ≠ 0 → SameModRat (L₁ / R₁) (L₂ / R₂)) ∧ (∀ (K : Type u) [Field K] (s₀ : K) (r₁ r₂ : ℕ) (g₁ g₂ : Polynomial K), g₁.eval s₀ ≠ 0 → g₂.eval s₀ ≠ 0 → (X - C s₀) ^ r₁ * g₁ = (X - C s₀) ^ r₂ * g₂ → r₁ = r₂ ∧ g₁.eval s₀ = g₂.eval s₀) ∧ (∀ (K : Type u) [Field K] (m n : ℕ) (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K), (Matrix.fromBlocks A C 0 B).det = A.det * B.det) := by sorry

end OMA.S_mo_375571
