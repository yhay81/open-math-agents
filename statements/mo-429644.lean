import Mathlib

/-!
# Algebraic de Rham Cycle Class Map: Rational Saturation and Torsion Kernel

Source: https://mathoverflow.net/questions/429644 (question body on whether
`c ∈ H²_dR(X_F)` with `N c` specializing to algebraic classes mod almost all
primes must lie in `im(c_{1,F} : Pic(X_F) ⊗ F → H²_dR(X_F))`).

1. Rational saturation equivalence: for any additive commutative group `P`
   (modeling `Pic(X_F)`), any `F`-vector space `H` over a field `F` of
   characteristic `0` (modeling `H²_dR(X_F)`), and any additive map `c₁ : P →+ H`,
   let `W := Submodule.span F (Set.range c₁)` (the `F`-span of `im c₁`, modeling
   `im(c₁ ⊗ F)`!). Then for any `c : H`:
   - `(∃ N : ℕ, 1 ≤ N ∧ (N : ℕ) • c ∈ W) ↔ c ∈ W` (rational saturation!).
   - In particular, if `∃ N : ℕ, 1 ≤ N ∧ N • c ∈ Set.range c₁`, then `c ∈ W`.
2. Torsion kernel: for any `c₁ : P →+ H` into a `ℚ`-vector space `H`, every
   torsion element `p : P` (`∃ n ≥ 1, n • p = 0`) lies in `ker c₁`!
   And if `c₁` vanishes on `p` only when `p` is torsion, then `ker c₁` equals
   the torsion subgroup of `P`.

What is not formalized: the de Rham analogue of the Tate/Grothendieck–Katz
`p`-curvature conjecture for `c₁ : Pic(X_F) ⊗ F → H²_dR(X_F)`.

Credit: @yhay81
-/

namespace OMA.S_mo_429644

theorem main : (∀ (F P H : Type) [Field F] [CharZero F] [AddCommGroup P] [AddCommGroup H] [Module F H] (c₁ : P →+ H), let W : Submodule F H := Submodule.span F (Set.range c₁); (∀ c : H, (∃ N : ℕ, 1 ≤ N ∧ N • c ∈ W) ↔ c ∈ W) ∧ (∀ c : H, (∃ N : ℕ, 1 ≤ N ∧ N • c ∈ Set.range c₁) → c ∈ W)) ∧ (∀ (P H : Type) [AddCommGroup P] [AddCommGroup H] [Module ℚ H] (c₁ : P →+ H) (p : P), (∃ n : ℕ, 1 ≤ n ∧ n • p = 0) → c₁ p = 0) := by sorry

end OMA.S_mo_429644
