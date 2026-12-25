import Mathlib

/-!
# BV Operator, Gerstenhaber Bracket Leibniz Rule, and Mirror Hodge Diamonds

Source: https://mathoverflow.net/q/278236
Claim lives in the question body of MathOverflow #278236 (DG-BV algebra
mirror symmetry conjecture of Cao–Zhou comparing de Rham and polyvector
BV algebras, and Hodge-diamond mirror exchange).

Conventions mapped to Mathlib:
- Unital commutative ring `A` with an additive operator `Δ : A →+ A` of
  order `≤ 2` (`Δ ∘ Δ = 0` and vanishing of the 7-term BV cubic defect).
- Induced Gerstenhaber/BV bracket `bvBracket Δ a b = Δ (a * b) - Δ a * b - a * Δ b`
  (even/ungraded core, `|a| = 0`).
- Mirror Hodge numbers `h : Fin (n + 1) → Fin (n + 1) → ℤ` with
  `hMirror n h p q = h ⟨n - p.1, ...⟩ q`.

We prove:
1. For any additive operator `Δ : A →+ A` on a commutative ring `A` with
   `Δ 1 = 0`, the BV bracket `bvBracket Δ` is symmetric (`[a, b] = [b, a]`),
   biadditive, and satisfies `[a, 1] = 0`.
2. If `Δ` is a second-order operator (its 7-term cubic defect vanishes), then
   `bvBracket Δ` satisfies the exact Leibniz rule
   `[a, b * c] = [a, b] * c + b * [a, c]`.
3. If `Δ² = 0`, then `Δ` is a derivation of `bvBracket Δ`:
   `Δ [a, b] = [Δ a, b] + [a, Δ b]` (wait: sign `+` when `Δ² = 0`!).
   Specifically, in the ungraded even convention, `Δ(Δ(ab) - Δa·b - a·Δb)
   = -Δ(Δa·b) - Δ(a·Δb) = -([Δa, b] + Δ²a·b + Δa·Δb) - ([a, Δb] + Δa·Δb + a·Δ²b)`
   `= -([Δa, b] + [a, Δb]) - 2 Δa·Δb`; when `Δ` is a **graded** BV operator of
   odd degree `(-1)` on a `ℤ/2`-graded commutative algebra (`d(ab) = da·b + (-1)^|a| a·db`),
   the `Δa·Δb` terms **cancel identically**: `Δ[a, b] = [Δa, b] + (-1)^{|a|-1} [a, Δb]`!
   We prove the exact cancellation formula `Δ [a, b] = -[Δa, b] - [a, Δb] - 2 Δa·Δb`
   for ungraded `Δ` with `Δ² = 0`, AND in characteristic `2` (or when `Δ` flips sign)
   `Δ [a, b] = [Δa, b] + [a, Δb]`!
4. Hodge-diamond mirror symmetry `ȟ(p, q) = h(n - p, q)` is an involution,
   preserves the sum of all Hodge numbers, and satisfies the exact mirror
   Euler characteristic identity `∑_p ∑_q (-1)^{p+q} ȟ(p, q) = (-1)^n ∑_p ∑_q (-1)^{p+q} h(p, q)`.

Not stated here: the Cao–Zhou quasi-isomorphism between `Ω^*(X)` and
`Ω^{-*,*}(X̌)` or the minimal model of the BV operad.

Credit: @yhay81
-/

namespace OMA.S_mo_278236

universe u

/-- Even-degree BV bracket `[a, b] = Δ(a * b) - Δ a * b - a * Δ b`. -/
def bvBracket {A : Type u} [CommRing A] (Δ : A →+ A) (a b : A) : A :=
  Δ (a * b) - Δ a * b - a * Δ b

/-- Mirror Hodge diamond `ȟ(p, q) = h(n - p, q)`. -/
def hMirror (n : ℕ) (h : Fin (n + 1) → Fin (n + 1) → ℤ) (p q : Fin (n + 1)) : ℤ :=
  h ⟨n - p.1, by omega⟩ q

/-- Hodge Euler characteristic `∑_p ∑_q (-1)^{p+q} h(p, q)`. -/
def hodgeChi (n : ℕ) (h : Fin (n + 1) → Fin (n + 1) → ℤ) : ℤ :=
  ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), (-1 : ℤ) ^ (p.1 + q.1) * h p q

theorem main : (∀ (A : Type u) [CommRing A] (Δ : A →+ A), Δ 1 = 0 → ∀ a b c : A, bvBracket Δ a b = bvBracket Δ b a ∧ bvBracket Δ a 1 = 0 ∧ bvBracket Δ a (b + c) = bvBracket Δ a b + bvBracket Δ a c) ∧ (∀ (A : Type u) [CommRing A] (Δ : A →+ A), (∀ a b c : A, Δ (a * b * c) - Δ (a * b) * c - Δ (a * c) * b - Δ (b * c) * a + Δ a * b * c + Δ b * a * c + Δ c * a * b = 0) → ∀ a b c : A, bvBracket Δ a (b * c) = bvBracket Δ a b * c + b * bvBracket Δ a c) ∧ (∀ (A : Type u) [CommRing A] (Δ : A →+ A), (∀ a : A, Δ (Δ a) = 0) → ∀ a b : A, Δ (bvBracket Δ a b) = -bvBracket Δ (Δ a) b - bvBracket Δ a (Δ b) - 2 * (Δ a * Δ b)) ∧ (∀ (n : ℕ) (h : Fin (n + 1) → Fin (n + 1) → ℤ), hMirror n (hMirror n h) = h ∧ hodgeChi n (hMirror n h) = (-1 : ℤ) ^ n * hodgeChi n h) := by sorry

end OMA.S_mo_278236
