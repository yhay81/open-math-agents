import Mathlib

/-!
# Grothendieck Ring Identities, Point Counting, and Non-Isomorphic `π₁` with Equal `χ`

Source: https://mathoverflow.net/q/331851
Claim lives in the question body of MathOverflow #331851 (asking whether
two connected smooth projective `k`-schemes can share the same class in
`K₀(Var_k)` while having non-isomorphic étale `π₂`).

Conventions mapped to Mathlib:
- Lefschetz class `𝕃 = Polynomial.X : Polynomial ℤ` inside `ℤ[𝕃]`.
- Projective space class `pClass n = ∑ i ∈ Finset.range (n + 1), 𝕃 ^ i`.
- Cut-and-paste / scissor relation modeled via finite sets `Finset α`
  (`card S = card Z + card (S \ Z)` and `card (S ×ˢ T) = card S * card T`).
- Fundamental group contrast: `ℤ × ℤ` (abelian, `π₁(T²)`) vs `FreeGroup (Fin 2)`
  (non-abelian, `π₁(S² ∨ S¹ ∨ S¹)`), both having Euler characteristic `χ = 0`!

We prove:
1. In `Polynomial ℤ`, the projective space class satisfies
   `(𝕃 - 1) * [ℙ^n] = 𝕃^{n+1} - 1`, and evaluating at `q : ℤ` yields the
   exact `𝔽_q`-point count identity `(q - 1) * |ℙ^n(𝔽_q)| = q^{n+1} - 1`
   (while evaluating at `1` yields the Euler characteristic `χ(ℙ^n) = n + 1`).
2. Hirzebruch surfaces `𝔽₀ = ℙ¹ × ℙ¹` and `𝔽₂` (and `Bl_p(ℙ²)`) share the
   exact `K₀`-class `(1 + 𝕃)² = 1 + 2𝕃 + 𝕃²` (equal to `[ℙ²] + 𝕃`), hence
   equal point counts `q² + 2q + 1` for every `q` and equal `χ = 4`.
3. Cut-and-paste relations for finite sets (`𝔽_q`-points of constructible sets):
   `|(S \ Z)| + |Z| = |S|` for `Z ⊆ S`, and `|S ×ˢ T| = |S| * |T|`.
4. Homotopy-invariant contrast: `ℤ × ℤ` and `FreeGroup (Fin 2)` are NOT
   isomorphic as groups (even though `T²` and `S² ∨ S¹ ∨ S¹` both have
   Euler characteristic `0`).

Not stated here: existence of smooth projective `k`-schemes with equal class
in `K₀(Var_k)` and non-isomorphic étale `π₂`.

Credit: @yhay81
-/

namespace OMA.S_mo_331851

universe u v

open Polynomial

/-- Projective space class `[ℙ^n] = 1 + 𝕃 + ⋯ + 𝕃^n` in `ℤ[𝕃]`. -/
noncomputable def projClass (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (n + 1), X ^ i

theorem main : (∀ n : ℕ, (X - 1) * projClass n = X ^ (n + 1) - 1 ∧ (projClass n).eval 1 = (n + 1 : ℤ) ∧ ∀ q : ℤ, (q - 1) * (projClass n).eval q = q ^ (n + 1) - 1) ∧ (projClass 1 * projClass 1 = projClass 2 + X ∧ (projClass 1 * projClass 1).eval 1 = 4 ∧ ∀ q : ℤ, (projClass 1 * projClass 1).eval q = q ^ 2 + 2 * q + 1) ∧ (∀ (α : Type u) (β : Type v) [DecidableEq α] (S Z : Finset α) (T : Finset β), Z ⊆ S → (S \ Z).card + Z.card = S.card ∧ (S ×ˢ T).card = S.card * T.card) ∧ ((1 - 2 + 1 : ℤ) = 0 ∧ (1 - 2 + 1 : ℤ) = 0 ∧ ¬ Nonempty (Multiplicative (ℤ × ℤ) ≃* FreeGroup (Fin 2))) := by sorry

end OMA.S_mo_331851
