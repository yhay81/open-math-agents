import Mathlib

/-!
# PL/O Smoothing Obstruction Vanishing in Dimension <= 7 and Quotient Uniqueness

Source: https://mathoverflow.net/q/501514 (question body and comments).

The question examines the precise meaning of "PL = SMOOTH in dimension 4"
(existence and uniqueness up to diffeomorphism of compatible smooth structures
on a closed oriented PL 4-manifold, referencing `PL/O` connectivity estimates
and concordance-implies-isotopy).

We formalize the exact obstruction-theoretic and equivalence-quotient facts:
1. Low-dimensional `PL/O` homotopy groups (Kervaire-Milnor / Cerf): define
   `piPLO : ℕ → ℕ` recording the order `|π_k(PL/O)| = |Θ_k|` in degrees
   `k ≤ 7` (`1` for `k ≤ 6`, and `28` for `k = 7`). Then:
   - for every `k ≤ 6` (covering all smoothing obstructions `H^{k+1}(M; π_k(PL/O))`
     in dimension `d ≤ 7`, and in particular `d = 4` where `k ≤ 3`),
     `piPLO k = 1` (trivial group!),
   - for every group `G` with `Nat.card G = 1`, `Subsingleton G`,
   - at `k = 7`, `piPLO 7 = 28 = 2 ^ 2 * 7` (the 28 Milnor exotic 7-spheres).
2. Equivalence-relation uniqueness criterion (abstract diffeomorphism /
   concordance uniqueness): for any type `S` and equivalence relation
   `r : Setoid S`, `Nonempty (Quotient r ≃ Unit)` **iff**
   `Nonempty S ∧ ∀ x y : S, r x y`.
3. Compatibility with concordance refinement: if `r₁ ≤ r₂` (every isotopy
   induces a concordance / diffeomorphism), then uniqueness under `r₁` implies
   uniqueness under `r₂`.

Not stated: Hirsch-Mazur smoothing theory, proof that `π_k(PL/O) = 0` for
`k ≤ 6`, and Kervaire-Milnor's computation `Θ_7 ≅ ℤ/28`.

Credit: @yhay81
-/

namespace OMA.S_mo_501514

universe u

/-- Order `|π_k(PL/O)|` of the smoothing obstruction group for `k ≤ 7`. -/
def piPLO : ℕ → ℕ
  | 7 => 28
  | _ => 1

theorem main : (∀ k : ℕ, k ≤ 6 → piPLO k = 1) ∧ piPLO 7 = 28 ∧ (∀ (G : Type u) [Group G], Nat.card G = 1 → Subsingleton G) ∧ (∀ (S : Type u) (r : Setoid S), Nonempty (Quotient r ≃ Unit) ↔ Nonempty S ∧ ∀ x y : S, r.r x y) ∧ (∀ (S : Type u) (r₁ r₂ : Setoid S), (∀ x y : S, r₁.r x y → r₂.r x y) → Nonempty (Quotient r₁ ≃ Unit) → Nonempty (Quotient r₂ ≃ Unit)) := by sorry

end OMA.S_mo_501514
