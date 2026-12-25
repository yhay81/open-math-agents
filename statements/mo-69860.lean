import Mathlib

/-!
# Algebraic Intersection Number, Parity, and Orientation Sign (Milnor h-Cobordism Lemma 7.2)

Source: https://mathoverflow.net/q/69860 (question body).

The question refers to Lemma 7.2 of Milnor's *Lectures on the h-Cobordism
Theorem*, where a homology class `Ψ(α)` is represented by an oriented disk
`D^λ` intersecting the belt sphere `S_R` transversely in a single point with
algebraic intersection number `S_R · D^λ = +1`.

We formalize the exact combinatorial and homology-intersection identities
behind this condition:
1. For any finite collection of transverse intersection signs
   `ε : Fin m → ℤ` with `∀ i, ε i = 1 ∨ ε i = -1`, define the algebraic
   intersection number `algInt ε = ∑ i : Fin m, ε i`:
   - `|algInt ε| ≤ m` (geometric intersection bounds algebraic intersection),
   - exact parity congruence: `Even ((m : ℤ) - algInt ε)` (canceling pairs of
     opposite signs via the Whitney trick changes `m` by `2`!),
   - orientation reversal: `algInt (-ε) = -algInt ε`.
2. Single transverse intersection characterization: if `m = 1` and `ε 0 = 1`,
   then `algInt ε = 1`, and for any `k : ℤ`, `k ∣ algInt ε → k = 1 ∨ k = -1`
   (a primitive homology generator is never divisible by any integer `|k| ≥ 2`!).
3. Graded-commutativity sign of complementary-dimension intersections in an
   `n`-manifold: `(-1 : ℤ) ^ (λ * (n - λ)) * (-1 : ℤ) ^ ((n - λ) * λ) = 1`.

Not stated: smooth transversality, handle-sliding proofs of Milnor's Lemma 7.2,
and the Whitney trick in dimension `n ≥ 6`.

Credit: @yhay81
-/

namespace OMA.S_mo_69860

/-- Algebraic intersection number of `m` signed transverse intersection points. -/
def algInt {m : ℕ} (ε : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, ε i

theorem main : (∀ (m : ℕ) (ε : Fin m → ℤ), (∀ i : Fin m, ε i = 1 ∨ ε i = -1) → |algInt ε| ≤ (m : ℤ) ∧ Even ((m : ℤ) - algInt ε) ∧ algInt (-ε) = -algInt ε) ∧ (∀ (ε : Fin 1 → ℤ), ε 0 = 1 → algInt ε = 1 ∧ ∀ k : ℤ, k ∣ algInt ε → k = 1 ∨ k = -1) ∧ (∀ n l : ℕ, (-1 : ℤ) ^ (l * (n - l)) * (-1 : ℤ) ^ ((n - l) * l) = 1) := by sorry

end OMA.S_mo_69860
