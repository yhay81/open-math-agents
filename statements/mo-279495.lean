import Mathlib

/-!
# Drinfeld Modules and Shtukas: Frobenius-Twisted `τ`-Linearity and Rank Formula

Source: https://mathoverflow.net/questions/279495 (question body comparing
Drinfeld modules and shtukas with two legs).

1. `p`-power semilinear (Frobenius-twisted) operators: for any commutative ring
   `R` of prime characteristic `p` (`CharP R p`), any `R`-module `M`, and any
   additive map `τ : M →+ M` satisfying the Drinfeld/shtuka commutation law
   `τ (a • m) = a ^ p • τ m`, iterating `k` times yields
   `τ^[k] (a • m) = a ^ (p ^ k) • τ^[k] m`.
2. Rank-`r` Drinfeld module degree additivity: if a ring homomorphism
   `φ : A →+* D` is paired with a degree function `deg : D → ℕ` on nonzero
   elements obeying `deg (x * y) = deg x + deg y` and `deg (φ t) = r` (`1 ≤ r`),
   then for every `n : ℕ`, `deg (φ (t ^ n)) = r * n` (modeling
   `deg_τ(φ_f) = r * deg_t(f)`).
3. Two-leg nilpotence (shtuka-to-Drinfeld module criterion): for a `p`-semilinear
   endomorphism `τ` with `τ (a • m) = a ^ p • τ m`, the kernel `ker τ` is an
   `R`-submodule of `M`.

What is not formalized: the equivalence of categories between Drinfeld modules
and rank-`r` shtukas with two legs, or Langlands correspondence for `GL_n`.

Credit: @yhay81
-/

namespace OMA.S_mo_279495

theorem main : (∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (M : Type) [AddCommGroup M] [Module R M] (τ : M →+ M), (∀ (a : R) (m : M), τ (a • m) = a ^ p • τ m) → (∀ (k : ℕ) (a : R) (m : M), τ^[k] (a • m) = a ^ (p ^ k) • τ^[k] m) ∧ (∃ K : Submodule R M, ∀ m : M, m ∈ K ↔ τ m = 0)) ∧ (∀ (A D : Type) [CommRing A] [CommRing D] (φ : A →+* D) (deg : D → ℕ) (t : A) (r : ℕ), deg 1 = 0 → (∀ x y : D, deg (x * y) = deg x + deg y) → deg (φ t) = r → ∀ n : ℕ, deg (φ (t ^ n)) = r * n) := by sorry

end OMA.S_mo_279495
