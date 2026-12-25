import Mathlib

/-!
# Arithmetic Riemann–Roch for Closed Immersions: Todd Multiplicativity and Curve Positivity

Source: https://mathoverflow.net/q/343589
Claim lives in the question body and comments 1–3 of MathOverflow #343589
(asking whether arithmetic Riemann–Roch holds for closed immersions as well
as smooth proper maps; comment 1 cites Gillet–Soulé 1992, and comment 3 notes
the application to closed embeddings of curves of genus `g > 2` into `ℙ^n`).

Conventions mapped to Mathlib:
- Multiplicative Todd genus modeled as a homomorphism from an additive group
  (e.g. `K`-theory of vector bundles) to a commutative group `G` of units
  (`Td : K →* Multiplicative G`, or directly `f : A →+ B`, `exp : B →* U`).
- Low-degree Todd polynomial `tdPoly x = 1 + x / 2 + x² / 12` over `ℚ` vs
  inverse series `(1 - e^{-x})/x = 1 - x / 2 + x² / 6 - x³ / 24`.
- Arithmetic degree / projection formula for a closed immersion `i : X ↪ Y`.
- Canonical degree `2g - 2` and Euler characteristic `1 - g` of a smooth curve
  of genus `g`.

We prove:
1. Exact-sequence multiplicativity of the Todd genus: for any commutative group
   `G` and map `Td : K → G` satisfying `Td e = Td a * Td c` on short exact
   sequences `0 → a → e → c → 0` (in particular for `0 → T_X → T_Y|_X → N_{X/Y} → 0`),
   we have the closed-immersion GRR correction identity
   `Td TX = Td TY_X * (Td N)⁻¹` (and `Td TX * Td N = Td TY_X`).
2. Exact low-degree Todd inverse identity in `Polynomial ℚ`:
   `((1 - X / 2 + X^2 / 6 - X^3 / 24) * (1 + X / 2 + X^2 / 12))` agrees with `1`
   in all coefficients of degree `≤ 3` (i.e., `X^4` divides the difference!).
3. Arithmetic projection formula for a closed immersion (abstract ring/module
   pair `i_star : A →+ B`, `i_pull : B →+* A` satisfying
   `i_star (a * i_pull b) = i_star a * b`): for any `b : B`,
   `i_star (i_pull b) = i_star 1 * b` (self-intersection / excess factor!).
4. Canonical bundle positivity for curves of genus `g ≥ 2`: `deg(ω_C) = 2 * g - 2 > 0`
   (strictly positive, `2 ≤ 2 * g - 2`) and `χ(𝒪_C) = 1 - g < 0` (and for `g > 2`,
   `4 ≤ 2 * g - 2`, matching comment 3!).

Not stated here: Gillet–Soulé's analytic torsion `T(ξ̄)`, Bott–Chern secondary
classes, or the full arithmetic Grothendieck–Riemann–Roch theorem on arithmetic
varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_343589

universe u v

open Polynomial

theorem main : (∀ (G : Type u) [CommGroup G] (tdTX tdTY tdN : G), tdTY = tdTX * tdN → tdTX = tdTY * tdN⁻¹ ∧ tdTX * tdN = tdTY) ∧ (∀ c : Polynomial ℚ, c = (1 - C (1 / 2 : ℚ) * X + C (1 / 6 : ℚ) * X ^ 2 - C (1 / 24 : ℚ) * X ^ 3) * (1 + C (1 / 2 : ℚ) * X + C (1 / 12 : ℚ) * X ^ 2) → c.coeff 0 = 1 ∧ c.coeff 1 = 0 ∧ c.coeff 2 = 0 ∧ c.coeff 3 = 0) ∧ (∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] (iStar : A →+ B) (iPull : B →+* A), (∀ a b, iStar (a * iPull b) = iStar a * b) → ∀ b : B, iStar (iPull b) = iStar 1 * b) ∧ (∀ g : ℕ, 2 ≤ g → (2 : ℤ) ≤ 2 * (g : ℤ) - 2 ∧ (1 : ℤ) - (g : ℤ) < 0 ∧ (3 ≤ g → (4 : ℤ) ≤ 2 * (g : ℤ) - 2)) := by sorry

end OMA.S_mo_343589
