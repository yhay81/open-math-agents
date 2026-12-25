import Mathlib

/-!
# Odd-Order Density `1 - 2^{-v₂(q - 1)}` for Fermat Surface Unirationality

Source: https://mathoverflow.net/questions/383089 (question body stating that
for an odd prime `q`, the density of primes `p` for which the degree-`q` Fermat
surface over `𝔽̄_p` is unirational is `1 - 2^{-ν₂(q - 1)}`).

By Shioda–Katsura, the degree-`q` Fermat surface over `𝔽̄_p` (`p ≠ q`) is
unirational iff `∃ ν ≥ 1, p^ν ≡ -1 (mod q)`, which holds iff `orderOf (p : (ZMod q)ˣ)`
is even:
1. For any odd prime `q` and unit `x : (ZMod q)ˣ`:
   `(∃ ν : ℕ, 1 ≤ ν ∧ x ^ ν = -1) ↔ Even (orderOf x)`.
2. Writing `q - 1 = 2 ^ a * m` with `m` odd (where `a = padicValNat 2 (q - 1)`),
   the number of units `x : (ZMod q)ˣ` with `Even (orderOf x)` is
   `(q - 1) - m`, so its exact rational density is
   `(#{x | Even (orderOf x)} : ℚ) / (q - 1) = 1 - (1 / 2) ^ a`!
3. Disjoint bad-reduction remark (`E₁ × E₂`): if `B₁ ∩ B₂ = ∅`, then any set
   `S ⊆ B₁ ∩ B₂` is empty.

What is not formalized: Shioda–Katsura's geometric theorem relating
`p^ν ≡ -1 (mod q)` to unirationality of the Fermat surface, or Chebotarev's
density theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_383089

theorem main : (∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → (∀ x : (ZMod q)ˣ, (∃ ν : ℕ, 1 ≤ ν ∧ x ^ ν = -1) ↔ Even (orderOf x)) ∧ (let a := padicValNat 2 (q - 1); ((Finset.univ.filter (fun x : (ZMod q)ˣ ↦ Even (orderOf x))).card : ℚ) / ((q - 1 : ℕ) : ℚ) = 1 - ((1 : ℚ) / 2) ^ a)) ∧ (∀ (P : Type) (B₁ B₂ S : Set P), B₁ ∩ B₂ = ∅ → S ⊆ B₁ → S ⊆ B₂ → S = ∅) := by sorry

end OMA.S_mo_383089
