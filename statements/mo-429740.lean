import Mathlib

/-!
# Rational Elliptic Surface from a Cubic Pencil and Trivial Tate–Shafarevich Twist

Source: https://mathoverflow.net/questions/429740 (question body on blowing up
the 9 base points of a pencil of cubics in `ℙ²` to get a rational elliptic
surface whose Tate–Shafarevich group is trivial).

1. Cubic pencil numerics in `ℙ²`:
   - `h⁰(ℙ², 𝒪(3)) = Nat.choose (3 + 2) 2 = 10` (so cubics form `ℙ⁹`, and a
     pencil is a `1`-dimensional linear system `ℙ¹`).
   - Bézout count for two cubics: `3 * 3 = 9` base points.
   - Blowing up `ℙ²` at `b` points gives Euler characteristic `χ = 3 + b` and
     canonical self-intersection `K² = 9 - b`; at `b = 9`, `χ = 12` and `K² = 0`
     (rational elliptic surface; `b = 9` is the unique value with `K² = 0`!).
   - Fiber arithmetic genus of a plane cubic: `(3 - 1) * (3 - 2) / 2 = 1`
     (in `ℕ`: `(3 - 1) * (3 - 2) = 2 * 1`).
2. Trivial Tate–Shafarevich group: for any additive group `Sha` with
   `Subsingleton Sha`, every twist class `ξ : Sha` equals `0` (so any
   logarithmic transform is untwisted / projective in the model of `[FM]`).

What is not formalized: constructing logarithmic transforms of complex elliptic
surfaces or proving `Sha(X) = 0` for a rational elliptic surface.

Credit: @yhay81
-/

namespace OMA.S_mo_429740

theorem main : (Nat.choose (3 + 2) 2 = 10 ∧ 3 * 3 = 9 ∧ (3 - 1) * (3 - 2) = 2 * 1 ∧ 3 + 9 = 12 ∧ 9 - 9 = 0) ∧ (∀ b : ℕ, (9 : ℤ) - b = 0 ↔ b = 9) ∧ (∀ (b : ℕ) (χ : ℤ), χ = 3 + b → χ + ((9 : ℤ) - b) = 12) ∧ (∀ (Sha : Type) [AddCommGroup Sha] [Subsingleton Sha] (ξ : Sha), ξ = 0) := by sorry

end OMA.S_mo_429740
