import Mathlib

/-!
# Stable Curve Arithmetic (2g-2+n > 0), Clutching Dimension Drop, and Non-Noetherian Ideal

Source: https://mathoverflow.net/q/459806 (question body and comments).

The question asks whether Deligne-Mumford's definition of a stable curve over
a non-Noetherian base scheme `S` (flat, proper, geometric fibers stable of
genus `g`) automatically implies local finite presentation.

We formalize both the exact Deligne-Mumford stability/clutching arithmetic and
a canonical non-Noetherian finite-presentation failure witness:
1. Exact characterization of stability `2g - 2 + n > 0` for `(g, n) : ℕ × ℕ`:
   `0 < 2 * (g : ℤ) - 2 + (n : ℤ) ↔ (g = 0 ∧ 3 ≤ n) ∨ (g = 1 ∧ 1 ≤ n) ∨ 2 ≤ g`.
2. Moduli dimension `modDim g n = 3 * (g : ℤ) - 3 + (n : ℤ)`:
   for every stable pair `(g, n)`, `0 ≤ modDim g n`, and
   `modDim g n = 0 ↔ g = 0 ∧ n = 3` (the rigid 3-pointed `ℙ¹`!).
3. Clutching preserves stability and cuts moduli dimension by `1` (boundary
   divisors):
   - Separating node `(g₁, n₁ + 1) # (g₂, n₂ + 1) → (g₁ + g₂, n₁ + n₂)`:
     preserves `2g - 2 + n > 0` and satisfies
     `modDim g₁ (n₁ + 1) + modDim g₂ (n₂ + 1) + 1 = modDim (g₁ + g₂) (n₁ + n₂)`.
   - Non-separating node `(g - 1, n + 2) → (g, n)` (`1 ≤ g`):
     preserves `2g - 2 + n > 0` and satisfies
     `modDim (g - 1) (n + 2) + 1 = modDim g n`.
4. Non-Noetherian finite-generation failure: in `MvPolynomial ℕ ℚ`, the
   augmentation ideal `Ideal.span { MvPolynomial.X n | n : ℕ }` is **not**
   finitely generated (illustrating how dropping Noetherian / finite-presentation
   hypotheses allows infinitely generated ideals and non-finitely-presented maps).

Not stated: schemes, flat proper morphisms, Deligne-Mumford stacks `ℳ_g`, and
de Jong's blog question on non-Noetherian stable curves.

Credit: @yhay81
-/

namespace OMA.S_mo_459806

/-- Dimension `3g - 3 + n` of the moduli space `ℳ_{g,n}`. -/
def modDim (g n : ℕ) : ℤ :=
  3 * (g : ℤ) - 3 + (n : ℤ)

theorem main : (∀ g n : ℕ, (0 < 2 * (g : ℤ) - 2 + (n : ℤ) ↔ (g = 0 ∧ 3 ≤ n) ∨ (g = 1 ∧ 1 ≤ n) ∨ 2 ≤ g) ∧ (0 < 2 * (g : ℤ) - 2 + (n : ℤ) → 0 ≤ modDim g n ∧ (modDim g n = 0 ↔ g = 0 ∧ n = 3))) ∧ (∀ g₁ g₂ n₁ n₂ : ℕ, 0 < 2 * (g₁ : ℤ) - 2 + (n₁ + 1 : ℤ) → 0 < 2 * (g₂ : ℤ) - 2 + (n₂ + 1 : ℤ) → 0 < 2 * ((g₁ + g₂ : ℕ) : ℤ) - 2 + ((n₁ + n₂ : ℕ) : ℤ) ∧ modDim g₁ (n₁ + 1) + modDim g₂ (n₂ + 1) + 1 = modDim (g₁ + g₂) (n₁ + n₂)) ∧ (∀ g n : ℕ, 1 ≤ g → 0 < 2 * ((g - 1 : ℕ) : ℤ) - 2 + ((n + 2 : ℕ) : ℤ) → 0 < 2 * (g : ℤ) - 2 + (n : ℤ) ∧ modDim (g - 1) (n + 2) + 1 = modDim g n) ∧ ¬ (Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))).FG := by sorry

end OMA.S_mo_459806
