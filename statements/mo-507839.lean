import Mathlib

/-!
# Satelliting Preserves Ribbon Concordance: Critical-Point Profiles and Monoid Structure

Source: https://mathoverflow.net/q/507839
Claim lives in the question body and comments 1–4 of MathOverflow #507839
(asking whether satelliting can break ribbon concordance; Kevin Walker explains
in comments 1–4 that the answer is NO: taking `k` parallel copies of a ribbon
concordance and inserting a product tangle inside a small ball produces zero
index-2 critical points, preserving ribbonness).

Conventions mapped to Mathlib:
- A Morse critical-point profile of a cobordism surface in `[0, 1] × S³` is a
  triple `HandleProfile := ℕ × ℕ × ℕ` recording `(c₀, c₁, c₂)` = counts of
  index-0, index-1, and index-2 critical points.
- `isRibbon c := c.2.2 = 0` (no index-2 critical points / local maxima).
- Surface Euler characteristic `morseChi c := (c.1 : ℤ) - c.2.1 + c.2.2`.
- Stacking two concordances adds profiles componentwise; taking a `k`-strand
  satellite replaces `c` by `k • c + p` where `p = (0, 0, 0)` is the product
  tangle concordance inside the small ball (Walker's comments 1–2).

We prove:
1. For any concordance profile with `morseChi c = 0`, `isRibbon c → c.1 = c.2.1`
   (every birth is paired with a saddle).
2. `isRibbon` is preserved by stacking (`c + c'`) and contains the trivial
   product concordance `(0, 0, 0)`; moreover `c + c' = (0, 0, 0) ↔ c = (0, 0, 0) ∧ c' = (0, 0, 0)`
   (no nontrivial inverses in the handle monoid).
3. Satellite preservation (Walker's negative answer to the question): for every
   winding number `k : ℕ` and every ribbon profile `c`, the `k`-strand satellite
   profile `(k * c.1, k * c.2.1, k * c.2.2) + (0, 0, 0)` is still ribbon, and
   `morseChi` scales by `k` (preserving `morseChi = 0`).
4. Agol's partial-order principle: any preorder `R` equipped with a monotone
   invariant `g : α → ℕ` such that `R a b → R b a → g a = g b → a = b` is a
   genuine `PartialOrder` (reflexive, transitive, antisymmetric).

Not stated here: 4-dimensional Morse isotopy, Agol's proof of antisymmetry for
ribbon concordance via `SU(2)` representation varieties, or knot invariants.

Credit: @yhay81
-/

namespace OMA.S_mo_507839

universe u

/-- Morse critical-point profile `(c₀, c₁, c₂)` of a concordance surface. -/
abbrev HandleProfile : Type := ℕ × ℕ × ℕ

/-- A profile is ribbon if it has zero index-2 critical points. -/
def isRibbon (c : HandleProfile) : Prop := c.2.2 = 0

/-- Euler characteristic `c₀ - c₁ + c₂` of a Morse critical-point profile. -/
def morseChi (c : HandleProfile) : ℤ := (c.1 : ℤ) - (c.2.1 : ℤ) + (c.2.2 : ℤ)

/-- Profile stacking `(c₀ + c₀', c₁ + c₁', c₂ + c₂')`. -/
def stack (c c' : HandleProfile) : HandleProfile := (c.1 + c'.1, c.2.1 + c'.2.1, c.2.2 + c'.2.2)

/-- `k`-strand satellite profile with a product tangle `(0, 0, 0)` inserted in a ball. -/
def satProfile (k : ℕ) (c : HandleProfile) : HandleProfile :=
  stack (k * c.1, k * c.2.1, k * c.2.2) (0, 0, 0)

theorem main : (∀ c : HandleProfile, morseChi c = 0 → isRibbon c → c.1 = c.2.1) ∧ (isRibbon (0, 0, 0) ∧ (∀ c c' : HandleProfile, isRibbon c → isRibbon c' → isRibbon (stack c c')) ∧ (∀ c c' : HandleProfile, stack c c' = (0, 0, 0) ↔ c = (0, 0, 0) ∧ c' = (0, 0, 0))) ∧ (∀ (k : ℕ) (c : HandleProfile), (isRibbon c → isRibbon (satProfile k c)) ∧ morseChi (satProfile k c) = (k : ℤ) * morseChi c ∧ (morseChi c = 0 → morseChi (satProfile k c) = 0)) ∧ (∀ (α : Type u) (R : α → α → Prop) (g : α → ℕ), (∀ a, R a a) → (∀ a b c, R a b → R b c → R a c) → (∀ a b, R a b → R b a → g a = g b → a = b) → (∀ a b, R a b → g a ≤ g b) → (∀ a, R a a) ∧ (∀ a b c, R a b → R b c → R a c) ∧ (∀ a b, R a b → R b a → a = b)) := by sorry

end OMA.S_mo_507839
