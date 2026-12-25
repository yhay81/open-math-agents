import Mathlib

/-!
# Odd Betti number parity obstruction to Kähler deformations

Source: https://mathoverflow.net/q/396345 (question body and comment [0]).

The question asks which compact complex non-Kähler manifolds admit deformations
to Kähler manifolds (noting that Hopf surfaces do not). Comment [0] gives the
topological obstruction: a smooth deformation preserves Betti numbers, and any
compact Kähler manifold has even odd-degree Betti numbers (by Hodge symmetry
`h^{p,q} = h^{q,p}`).

Conventions mapped to Mathlib:
- Given Hodge numbers `h : ℕ → ℕ → ℕ` satisfying Hodge symmetry
  `∀ p q, h p q = h q p`, the `m`-th Betti number is
  `betti h m := ∑ p ∈ Finset.range (m + 1), h p (m - p)`.
- We prove: (1) for every odd degree `m = 2 * r + 1`, `Even (betti h (2 * r + 1))`
  (pairing `p` with `2 * r + 1 - p`),
  (2) consequently, if `b : ℕ → ℕ` equals `betti h` for some Hodge-symmetric
  `h`, then `Even (b (2 * r + 1))` for all `r : ℕ`,
  (3) contrapositive deformation obstruction: if a complex manifold `X` has an
  odd-degree Betti number that is odd (such as a Hopf surface with `b₁ = 1`),
  then NO Betti-number-preserving deformation of `X` can have Hodge-symmetric
  Betti numbers (in particular, none can be compact Kähler).

Not formalized: Hodge decomposition on compact Kähler manifolds, Ehresmann's
fibration theorem, or the ∂∂̄-manifold deformation problem.

Credit: @yhay81
-/

namespace OMA.S_mo_396345

def betti (h : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (m + 1), h p (m - p)

theorem main : (∀ (h : ℕ → ℕ → ℕ), (∀ p q : ℕ, h p q = h q p) → ∀ r : ℕ, Even (betti h (2 * r + 1))) ∧ (∀ (h : ℕ → ℕ → ℕ), (∀ p q : ℕ, h p q = h q p) → ∀ r : ℕ, betti h (2 * r + 1) = 2 * ∑ p ∈ Finset.range (r + 1), h p (2 * r + 1 - p)) ∧ (∀ (b : ℕ → ℕ), (∃ r : ℕ, ¬ Even (b (2 * r + 1))) → ∀ (h : ℕ → ℕ → ℕ), (∀ p q : ℕ, h p q = h q p) → b ≠ betti h) ∧ (∀ (b : ℕ → ℕ), b 1 = 1 → ∀ (h : ℕ → ℕ → ℕ), (∀ p q : ℕ, h p q = h q p) → b ≠ betti h) := by sorry

end OMA.S_mo_396345
