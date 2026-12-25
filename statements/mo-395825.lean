import Mathlib

/-!
# Hypergeometric Parameter Balance, Non-Resonance, and Finite-Field Character Sum

Source: https://mathoverflow.net/questions/395825 (question body on hypergeometric
motives over `ℚ` following Beukers–Cohen–Mellit).

1. Balance and non-resonance for hypergeometric parameter tuples
   `α, β : Fin n → ℚ`:
   - If `α` and `β` are balanced (`∑ α = ∑ β`) and `α` is shifted by `c : ℚ`,
     shifting `β` by `c` preserves both balance and all differences `α i - β j`
     (hence preserves the non-resonance / irreducibility condition
     `∀ i j, ¬ ∃ k : ℤ, α i - β j = k`).
   - Non-resonance implies strict disjointness mod `ℤ` (`∀ i j, α i ≠ β j`).
2. Self-duality of hypergeometric tuples: reversing signs `α ↦ -α`, `β ↦ -β`
   preserves balance and non-resonance.
3. Multiplicative character orthogonality over a finite field `F` (modeling
   finite hypergeometric functions `H_q(α, β | t)`): for any nontrivial character
   `χ : Fˣ →* ℂˣ`, `∑ x : Fˣ, (χ x : ℂ) = 0`, and `χ (-1) = 1 ∨ χ (-1) = -1`.

What is not formalized: constructing a pure Chow motive for hypergeometric
parameters or proving smoothness of Beukers–Cohen–Mellit's projective models.

Credit: @yhay81
-/

namespace OMA.S_mo_395825

theorem main : (∀ (n : ℕ) (α β : Fin n → ℚ) (c : ℚ), (∑ i, α i = ∑ i, β i → ∑ i, (α i + c) = ∑ i, (β i + c)) ∧ (∑ i, α i = ∑ i, β i → ∑ i, (-α i) = ∑ i, (-β i)) ∧ ((∀ i j, ¬ ∃ k : ℤ, α i - β j = k) → (∀ i j, ¬ ∃ k : ℤ, (α i + c) - (β j + c) = k) ∧ (∀ i j, ¬ ∃ k : ℤ, (-α i) - (-β j) = k) ∧ (∀ i j, α i ≠ β j))) ∧ (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (χ : Fˣ →* ℂˣ), (∃ g : Fˣ, χ g ≠ 1) → (∑ x : Fˣ, (χ x : ℂ)) = 0 ∧ ((χ (-1) : ℂ) = 1 ∨ (χ (-1) : ℂ) = -1)) := by sorry

end OMA.S_mo_395825
