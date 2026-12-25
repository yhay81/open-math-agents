import Mathlib

/-!
# Morse Inequalities and Rank-Nullity Homology Bounds for Finite Chain Complexes

Source: https://mathoverflow.net/q/414178 (question body and comments).

The question asks about applications of derived algebraic geometry to Morse
theory and the topology of complex varieties (comments mention virtual
fundamental classes, critical loci, and Floer homology).

We formalize the exact algebraic backbone of the Morse inequalities and
critical-locus homology bounds:
1. Rank-nullity homology inequality for a composable pair of linear maps
   `f : U →ₗ[K] V`, `g : V →ₗ[K] W` between finite-dimensional vector spaces
   with `g ∘ₗ f = 0`: `LinearMap.range f ≤ LinearMap.ker g`,
   `finrank K (range f) ≤ finrank K (ker g)`, and
   `finrank K (ker g) - finrank K (range f) + finrank K (range f) + finrank K (range g) = finrank K V`.
2. Weak and strong Morse inequalities for any finite sequence of critical-point
   counts `c : ℕ → ℕ` and boundary ranks `r : ℕ → ℕ` satisfying `r 0 = 0` and
   `∀ k, r k + r (k + 1) ≤ c k` (with Betti numbers `b k = c k - r k - r (k + 1)`):
   - Weak Morse inequality: `b k ≤ c k`.
   - Strong Morse inequality (alternating partial sums): for every `m : ℕ`,
     `∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (c k - b k) = r (m + 1)`
     and therefore
     `∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * b k ≤ ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * c k`.
   - Exact Euler-characteristic equality: if `r (n + 1) = 0`, then
     `∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * b k = ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * c k`.

Not stated: derived schemes, virtual fundamental classes, and Lefschetz
hyperplane theorem proofs via derived algebraic geometry.

Credit: @yhay81
-/

namespace OMA.S_mo_414178

universe u

theorem main : (∀ (K : Type u) [Field K] (U V W : Type u) [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : U →ₗ[K] V) (g : V →ₗ[K] W), g.comp f = 0 → LinearMap.range f ≤ LinearMap.ker g ∧ Module.finrank K (LinearMap.range f) ≤ Module.finrank K (LinearMap.ker g) ∧ (Module.finrank K (LinearMap.ker g) - Module.finrank K (LinearMap.range f)) + Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.range g) = Module.finrank K V) ∧ (∀ (c r b : ℕ → ℕ), r 0 = 0 → (∀ k : ℕ, r k + r (k + 1) ≤ c k) → (∀ k : ℕ, b k = c k - r k - r (k + 1)) → (∀ k : ℕ, b k ≤ c k) ∧ (∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * ((c k : ℤ) - (b k : ℤ))) = (r (m + 1) : ℤ) ∧ (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (b k : ℤ)) ≤ (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (c k : ℤ))) ∧ (∀ n : ℕ, r (n + 1) = 0 → (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (b k : ℤ)) = (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (c k : ℤ)))) := by sorry

end OMA.S_mo_414178
