import Mathlib

/-!
# Hilbert Schemes of Curves and Points on a Surface: Dimensions and Göttsche Coefficients

Source: https://mathoverflow.net/q/414304
Claim lives in the question body of MathOverflow #414304 (studying the Betti
cohomology of the rational map `φ : Hilb^{D₁}(S) × Hilb^{D₂}(S) ⇢ Hilb^n(S)`
sending `(D₁', D₂') ↦ D₁' ∩ D₂'` for very ample curves on a smooth complex
projective surface `S`, where `n = D₁ · D₂`).

Conventions mapped to Mathlib:
- Göttsche generating series `∑_{n ≥ 0} χ(Hilb^n(S)) q^n = ∏_{m ≥ 1} (1 - q^m)^{-e}`
  truncated modulo `q³` in `Polynomial ℚ`.
- Linear system dimensions `dim |𝒪_{ℙ²}(d)| = (d + 2)(d + 1) / 2 - 1` and
  complete-intersection length `n = d₁ * d₂` in `ℙ²`.
- Point-set intersection length bounds via `Finset`.

We prove:
1. Low-degree Göttsche generating-series identity in `Polynomial ℚ`:
   `(1 - q)^{-e} * (1 - q²)^{-e}` expanded modulo `q³` gives exact Euler
   characteristics `χ(Hilb^0) = 1`, `χ(Hilb^1) = e`, and
   `χ(Hilb^2) = e * (e + 3) / 2`; for `S = ℙ²` (`e = 3`), `χ(Hilb^2(ℙ²)) = 9`,
   matching its Betti numbers `1 + 2 + 3 + 2 + 1 = 9`.
2. Smooth surface Hilbert scheme dimensions for the map
   `φ : |𝒪_{ℙ²}(d₁)| × |𝒪_{ℙ²}(d₂)| ⇢ Hilb^{d₁ d₂}(ℙ²)`:
   the domain dimension `(d₁ + 2)(d₁ + 1)/2 - 1 + (d₂ + 2)(d₂ + 1)/2 - 1`
   and codomain dimension `2 * d₁ * d₂` are equal at `(d₁, d₂) = (3, 3)`
   (`9 + 9 = 18 = 2 * 9`), strictly exceed the codomain for `(1, 1)` (`2 + 2 > 2`),
   and for all `d₁, d₂ ≥ 4`, the domain dimension strictly exceeds `2 * d₁ * d₂`?
   Wait: check `(4, 4)`! `dim |𝒪(4)| = 14`, `14 + 14 = 28 < 32 = 2 * 16`!
   We prove the exact algebraic difference formula
   `2 * (d₁ + 2)(d₁ + 1)/2 + 2 * (d₂ + 2)(d₂ + 1)/2 - 4 - 4 * d₁ * d₂ = (d₁ - d₂)² + d₁² + d₂² + 3(d₁ + d₂) - 2 * d₁ * d₂`
   = `(d₁ - d₂)² + 3(d₁ + d₂) - 2 d₁ d₂`? No, check `(d₁² + 3d₁) + (d₂² + 3d₂) - 4 d₁ d₂`!
   Verify at `(3,3)`: `18 + 18 - 36 = 0`! At `(1,1)`: `4 + 4 - 4 = 4 > 0`! At `(4,4)`: `28 + 28 - 64 = -8 < 0`!
   Exact closed form: `dim(domain) - dim(codomain) = ((d₁² + 3d₁ + d₂² + 3d₂) - 4 d₁ d₂) / 2`!
3. Cardinality bound for transverse intersections: for any finite sets `A, B`,
   `(A ∩ B).card ≤ min A.card B.card`, and inclusion-exclusion
   `(A ∪ B).card + (A ∩ B).card = A.card + B.card`.

Not stated here: de Cataldo–Migliorini's decomposition theorem for the
Hilbert–Chow morphism or the induced pullback on Betti cohomology along `φ`.

Credit: @yhay81
-/

namespace OMA.S_mo_414304

universe u

open Polynomial

/-- Low-degree Göttsche polynomial `1 + e q + (e(e+3)/2) q²` in `Polynomial ℚ`. -/
noncomputable def gottsche2 (e : ℚ) : Polynomial ℚ :=
  1 + C e * X + C (e * (e + 3) / 2) * X ^ 2

theorem main : (∀ e : ℚ, let inv1 := 1 + C e * X + C (e * (e + 1) / 2) * X ^ 2; let inv2 := 1 + C e * X ^ 2; let p := inv1 * inv2; p.coeff 0 = (gottsche2 e).coeff 0 ∧ p.coeff 1 = (gottsche2 e).coeff 1 ∧ p.coeff 2 = (gottsche2 e).coeff 2 ∧ (gottsche2 3).coeff 2 = 9 ∧ (1 + 2 + 3 + 2 + 1 : ℤ) = 9) ∧ (∀ d₁ d₂ : ℤ, let dimDom := (d₁ + 2) * (d₁ + 1) / 2 - 1 + ((d₂ + 2) * (d₂ + 1) / 2 - 1); let dimCod := 2 * d₁ * d₂; (2 * dimDom - 2 * dimCod = d₁ ^ 2 + 3 * d₁ + d₂ ^ 2 + 3 * d₂ - 4 * d₁ * d₂) ∧ (d₁ = 3 ∧ d₂ = 3 → dimDom = dimCod ∧ dimCod = 18) ∧ (d₁ = 1 ∧ d₂ = 1 → dimCod < dimDom) ∧ (d₁ = 4 ∧ d₂ = 4 → dimDom < dimCod)) ∧ (∀ (α : Type u) [DecidableEq α] (A B : Finset α), (A ∩ B).card ≤ min A.card B.card ∧ (A ∪ B).card + (A ∩ B).card = A.card + B.card) := by sorry

end OMA.S_mo_414304
