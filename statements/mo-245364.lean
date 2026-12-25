import Mathlib

/-!
# Integral-to-Rational Intersection Pairing Compatibility and Parity Skew-Symmetry

Source: https://mathoverflow.net/q/245364 (question body).

The question asks whether Deligne's problem on the rationality of the `ℓ`-adic
intersection number `κ` between reductions of Hodge classes on two different
characteristic-0 lifts `A₁, A₂` of an abelian variety `A` over `𝔽̄_q` has been
solved.

We formalize the foundational algebra of integral-to-rational intersection
pairings modeled by a matrix `M : Matrix (Fin n) (Fin n) ℤ`:
1. Rationality of integral pairings: extending `M` to `ℚ` via `M.map Int.cast`,
   the pairing of any two integral classes `z₁, z₂ : Fin n → ℤ` lies strictly
   in the image of `ℤ ↪ ℚ`:
   `dotProduct (Int.cast ∘ z₁) ((M.map Int.cast).mulVec (Int.cast ∘ z₂)) = (dotProduct z₁ (M.mulVec z₂) : ℚ)`.
2. Graded-symmetry of complementary-dimension pairings:
   - If `Mᵀ = M` (even degree), then `dotProduct z₁ (M.mulVec z₂) = dotProduct z₂ (M.mulVec z₁)`.
   - If `Mᵀ = -M` (odd degree), then `dotProduct z₁ (M.mulVec z₂) = -dotProduct z₂ (M.mulVec z₁)`
     and every self-intersection vanishes (`dotProduct z (M.mulVec z) = 0`).
3. Compatibility with base change `ℤ → ℚ` and `ℚ → ℂ`: if `κ : ℚ` satisfies
   `κ = (k : ℚ)` for `k : ℤ`, its image in `ℂ` is invariant under every ring
   endomorphism `σ : ℂ →+* ℂ` (Galois/automorphism invariance of rational
   intersection numbers!).

Not stated: abelian varieties over `𝔽̄_q`, `ℓ`-adic cohomology, Hodge classes,
and Deligne's open rationality question.

Credit: @yhay81
-/

namespace OMA.S_mo_245364

theorem main : (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (z₁ z₂ : Fin n → ℤ), dotProduct (fun i => (z₁ i : ℚ)) ((M.map (Int.cast : ℤ → ℚ)).mulVec (fun j => (z₂ j : ℚ))) = ((dotProduct z₁ (M.mulVec z₂) : ℤ) : ℚ)) ∧ (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (z₁ z₂ : Fin n → ℤ), (M.transpose = M → dotProduct z₁ (M.mulVec z₂) = dotProduct z₂ (M.mulVec z₁)) ∧ (M.transpose = -M → dotProduct z₁ (M.mulVec z₂) = -dotProduct z₂ (M.mulVec z₁) ∧ dotProduct z₁ (M.mulVec z₁) = 0)) ∧ (∀ (q : ℚ) (σ : ℂ →+* ℂ), σ (q : ℂ) = (q : ℂ)) := by sorry

end OMA.S_mo_245364
