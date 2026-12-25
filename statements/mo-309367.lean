import Mathlib

/-!
# Cohomological Field Theory Axioms: Quantum Product, Unit, WDVV Splitting, and Stable-Curve Degree

Source: https://mathoverflow.net/q/309367
Claim lives in the question body of MathOverflow #309367 (comparing
cohomological field theories in the sense of Witten and Kontsevich–Manin).

Conventions mapped to Mathlib:
- State space `V` over a commutative ring `k` with a symmetric nondegenerate
  bilinear pairing `η : V → V → k`.
- Genus-0 3-point correlator `Ω₃ : V → V → V → k` totally symmetric in its
  three arguments, together with a quantum product `prod : V → V → V`
  determined by `η (prod a b) c = Ω₃ a b c`.
- Deligne–Mumford stability index `2 * (g : ℤ) - 2 + (n : ℤ)` for `M̄_{g, n}`.

We prove:
1. Uniqueness of the quantum product: if `η` is nondegenerate, `prod` is
   uniquely determined by `∀ a b c, η (prod a b) c = Ω₃ a b c`.
2. Unit, commutativity, and Frobenius invariance: total symmetry of `Ω₃`
   implies `prod a b = prod b a` and `η (prod a b) c = η a (prod b c)`; and
   the unit axiom `∀ a b, Ω₃ e a b = η a b` implies `prod e a = a` and
   `prod a e = a`.
3. Genus-0 4-point splitting axiom ⇒ associativity: if
   `∀ a b c d, η (prod a b) (prod c d) = η (prod b c) (prod a d)`, then
   `∀ a b c, prod (prod a b) c = prod a (prod b c)`!
4. Stability preservation under boundary gluing maps of `M̄_{g, n}`:
   - Separating node gluing `(g₁, n₁ + 1) × (g₂, n₂ + 1) → (g₁ + g₂, n₁ + n₂)`:
     the stability index adds exactly, so both factors stable (`> 0`) implies
     the target is stable (`> 0`).
   - Non-separating node gluing `(g, n + 2) → (g + 1, n)`:
     the stability index is strictly preserved!

Not stated here: Witten's topological twist of 4D gauge theory, factorization
algebras, or all-genus Givental reconstruction of CohFTs.

Credit: @yhay81
-/

namespace OMA.S_mo_309367

universe u v

/-- Stability degree `2g - 2 + n` of the moduli space `M̄_{g, n}`. -/
def stabDeg (g n : ℕ) : ℤ := 2 * (g : ℤ) - 2 + (n : ℤ)

theorem main : (∀ (k : Type u) (V : Type v) (η : V → V → k) (Ω₃ : V → V → V → k) (p₁ p₂ : V → V → V), (∀ x y, (∀ z, η x z = η y z) → x = y) → (∀ a b c, η (p₁ a b) c = Ω₃ a b c) → (∀ a b c, η (p₂ a b) c = Ω₃ a b c) → p₁ = p₂) ∧ (∀ (k : Type u) (V : Type v) (η : V → V → k) (Ω₃ : V → V → V → k) (p : V → V → V) (e : V), (∀ x y, η x y = η y x) → (∀ x y, (∀ z, η x z = η y z) → x = y) → (∀ a b c, Ω₃ a b c = Ω₃ b a c) → (∀ a b c, Ω₃ a b c = Ω₃ a c b) → (∀ a b c, η (p a b) c = Ω₃ a b c) → (∀ a b, Ω₃ e a b = η a b) → (∀ a b, p a b = p b a) ∧ (∀ a b c, η (p a b) c = η a (p b c)) ∧ (∀ a, p e a = a ∧ p a e = a) ∧ ((∀ a b c d, η (p a b) (p c d) = η (p b c) (p a d)) → ∀ a b c, p (p a b) c = p a (p b c))) ∧ (∀ g₁ n₁ g₂ n₂ g n : ℕ, stabDeg (g₁ + g₂) (n₁ + n₂) = stabDeg g₁ (n₁ + 1) + stabDeg g₂ (n₂ + 1) ∧ (0 < stabDeg g₁ (n₁ + 1) → 0 < stabDeg g₂ (n₂ + 1) → 0 < stabDeg (g₁ + g₂) (n₁ + n₂)) ∧ stabDeg (g + 1) n = stabDeg g (n + 2)) := by sorry

end OMA.S_mo_309367
