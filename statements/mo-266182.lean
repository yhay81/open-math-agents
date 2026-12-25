import Mathlib

/-!
# Degree-6 Genus-4 Complete Intersection Curves in `ℙ³` and Hilbert Scheme Dimension

Source: https://mathoverflow.net/questions/266182 (question body on the Hilbert
scheme of degree-6 genus-4 curves in `ℙ³`, complete intersections of a quadric
and a cubic).

1. Complete intersection invariants for bidegree `(d₁, d₂)` surfaces in `ℙ³`:
   degree `d = d₁ * d₂` and arithmetic genus formula
   `2g - 2 = d₁ * d₂ * (d₁ + d₂ - 4)` (in `ℤ`, always even!).
   For `(d₁, d₂) = (2, 3)`: `d = 6`, `g = 4`, and `2g - 2 = 6 = d` (canonical curve!).
2. Expected dimension of the family of smooth `(2, 3)` complete intersections in `ℙ³`:
   using `h⁰(ℙ³, O(k)) = Nat.choose (k + 3) 3`,
   - `h⁰(O(2)) = 10`, so `ℙ H⁰(O(2))` has dimension `9`.
   - `h⁰(O(3)) = 20`, multiples of `Q` have dimension `h⁰(O(1)) = 4`,
     so choosing `[S]` mod `Q · H⁰(O(1))` has dimension `20 - 4 - 1 = 15`.
   - Total parameter dimension `9 + 15 = 24 = (3 * 4 - 3) + (4^2 - 1) = dim M_4 + dim PGL_4`.
3. Every pair `(2, 3)` is uniquely determined up to swap by its degree `6` and
   sum `5` among positive integers `d₁, d₂ ≥ 2` (`d₁ * d₂ = 6` implies `{d₁, d₂} = {2, 3}`).

What is not formalized: determining the irreducible components or smoothness
of the Hilbert scheme `Hilb_{6t - 3}(ℙ³)` or degenerations to nonreduced curves.

Credit: @yhay81
-/

namespace OMA.S_mo_266182

theorem main : (∀ d₁ d₂ : ℤ, Even (d₁ * d₂ * (d₁ + d₂ - 4))) ∧ ((2 : ℤ) * 3 = 6 ∧ (2 : ℤ) * 3 * (2 + 3 - 4) = 2 * 4 - 2) ∧ (Nat.choose (1 + 3) 3 = 4 ∧ Nat.choose (2 + 3) 3 = 10 ∧ Nat.choose (3 + 3) 3 = 20 ∧ (Nat.choose (2 + 3) 3 - 1) + (Nat.choose (3 + 3) 3 - Nat.choose (1 + 3) 3 - 1) = 24 ∧ (3 * 4 - 3) + (4 ^ 2 - 1) = 24) ∧ (∀ d₁ d₂ : ℕ, 2 ≤ d₁ → 2 ≤ d₂ → d₁ * d₂ = 6 → (d₁ = 2 ∧ d₂ = 3) ∨ (d₁ = 3 ∧ d₂ = 2)) := by sorry

end OMA.S_mo_266182
