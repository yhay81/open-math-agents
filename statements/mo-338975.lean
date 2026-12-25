import Mathlib

/-!
# Weighted Projective Lines `ℙ(2, 2)` and `ℙ(1, 3)` and Roots of Unity

Source: https://mathoverflow.net/questions/338975 (question body noting that
the compactified stack of elliptic curves with level-2 structure is `ℙ(2, 2)`
over `ℤ[1/2]` and with `Γ₁(3)` structure is `ℙ(1, 3)` over `ℤ[1/3]`).

1. Weighted `𝔾_m`-action: for weights `(w₁, w₂) : ℕ × ℕ` and any commutative
   ring `R`, `u ↦ (u^{w₁} * x, u^{w₂} * y)` defines a group action of `Rˣ` on
   `R × R`.
2. Stabilizer of a generic point `(x, y)` with `x, y ∈ Rˣ` in `ℙ(w₁, w₂)`:
   `u : Rˣ` fixes `(x, y)` iff `u ^ w₁ = 1 ∧ u ^ w₂ = 1`, iff
   `u ^ Nat.gcd w₁ w₂ = 1` (`μ_{gcd(w₁, w₂)}`)!
   - For `ℙ(2, 2)` (full level-2 structure): `gcd(2, 2) = 2`, so the generic
     stabilizer is `μ₂(R)` (which equals `{1, -1}` in any field of char `≠ 2`!).
   - For `ℙ(1, 3)` (`Γ₁(3)` structure): `gcd(1, 3) = 1`, so the generic
     stabilizer is trivial, while the special point `(0, 1)` has stabilizer `μ₃(R)`!

What is not formalized: explicitly presenting the compactified modular stack
`X(3)` of elliptic curves with full level-3 structure over `ℤ[1/3]`.

Credit: @yhay81
-/

namespace OMA.S_mo_338975

theorem main : (∀ (R : Type) [CommRing R] (w₁ w₂ : ℕ) (x y : Rˣ) (u : Rˣ), ((u : R) ^ w₁ * (x : R) = (x : R) ∧ (u : R) ^ w₂ * (y : R) = (y : R)) ↔ (u : Rˣ) ^ Nat.gcd w₁ w₂ = 1) ∧ (Nat.gcd 2 2 = 2 ∧ Nat.gcd 1 3 = 1) ∧ (∀ (K : Type) [Field K] (u : Kˣ), u ^ 2 = 1 ↔ u = 1 ∨ u = -1) ∧ (∀ (R : Type) [CommRing R] (y : Rˣ) (u : Rˣ), ((u : R) ^ 1 * (0 : R) = 0 ∧ (u : R) ^ 3 * (y : R) = (y : R)) ↔ u ^ 3 = 1) := by sorry

end OMA.S_mo_338975
