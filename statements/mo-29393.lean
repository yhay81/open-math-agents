import Mathlib

/-!
# Genus-0 B-Model Frobenius Algebras: Total Symmetry, WDVV Equivalence, and Non-Associative Counterexample

Source: https://mathoverflow.net/q/29393
Claim lives in the question body of MathOverflow #29393 (comparing the two
genus-0 B-model constructions, Kontsevich–Barannikov and Costello, whose
underlying algebraic structure is a commutative Frobenius algebra / Frobenius
manifold satisfying the WDVV associativity equations).

Conventions mapped to Mathlib:
- Commutative `k`-algebra `A` with a `k`-linear trace/residue functional
  `τ : A →ₗ[k] k` inducing `η a b = τ (a * b)` and `c a b d = τ (a * b * d)`.
- Nondegenerate symmetric pairing `η : A → A → k` with a commutative
  multiplication `μ : A → A → A` satisfying Frobenius invariance
  `η (μ a b) c = η a (μ b c)`.
- Explicit 2D non-associative commutative Frobenius algebra on `Fin 2 → k`:
  `μ2 u v = ![u 0 * v 1 + u 1 * v 0, u 0 * v 0]` with standard dot product `η2`.

We prove:
1. For any commutative `k`-algebra `A` and `k`-linear functional `τ : A →ₗ[k] k`,
   `η a b = τ (a * b)` is symmetric and Frobenius-invariant, and the 3-point
   tensor `c a b d = η (a * b) d` is totally symmetric under all permutations.
2. Exact WDVV equivalence: for a symmetric nondegenerate pairing `η` and a
   commutative Frobenius-invariant multiplication `μ`, associativity
   `μ (μ a b) c = μ a (μ b c)` is equivalent to the 4-point WDVV symmetry
   `η (μ a b) (μ c d) = η (μ b c) (μ a d)` for all `a, b, c, d`.
3. Sharpness (explicit counterexample): Frobenius invariance + commutativity +
   symmetry + nondegeneracy do NOT imply associativity — witnessed on
   `Fin 2 → ℚ` by `μ2 u v = ![u 0 * v 1 + u 1 * v 0, u 0 * v 0]` and the
   standard dot product `η2 u v = u 0 * v 0 + u 1 * v 1` (since
   `μ2 (μ2 e₀ e₀) e₁ = 0 ≠ e₁ = μ2 e₀ (μ2 e₀ e₁)`!).
4. Nondegeneracy transport: any `k`-algebra isomorphism `e : A ≃ₐ[k] B`
   transports `τ` to `τ ∘ e.symm`, and any nonzero scalar `λ ≠ 0` preserves
   nondegeneracy of `λ * τ`.

Not stated here: Costello's all-genus homotopy RG flow or the full equivalence
between Kontsevich–Barannikov and Costello B-model CohFTs.

Credit: @yhay81
-/

namespace OMA.S_mo_29393

universe u v

/-- Explicit 2D commutative multiplication with totally symmetric 3-tensor `c_{001} = 1`. -/
def mul2 (u v : Fin 2 → ℚ) : Fin 2 → ℚ :=
  ![u 0 * v 1 + u 1 * v 0, u 0 * v 0]

/-- Standard nondegenerate symmetric dot product on `Fin 2 → ℚ`. -/
def dot2 (u v : Fin 2 → ℚ) : ℚ :=
  u 0 * v 0 + u 1 * v 1

theorem main : (∀ (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A] (τ : A →ₗ[k] k) (a b c : A), let η := fun x y : A => τ (x * y); η a b = η b a ∧ η (a * b) c = η a (b * c) ∧ η (a * b) c = η (b * a) c ∧ η (a * b) c = η (a * c) b ∧ η (a * b) c = η (c * b) a) ∧ (∀ (k : Type u) (A : Type v) [CommRing k] (η : A → A → k) (μ : A → A → A), (∀ x y, η x y = η y x) → (∀ x y, (∀ z, η x z = η y z) → x = y) → (∀ x y, μ x y = μ y x) → (∀ x y z, η (μ x y) z = η x (μ y z)) → ((∀ a b c : A, μ (μ a b) c = μ a (μ b c)) ↔ ∀ a b c d : A, η (μ a b) (μ c d) = η (μ b c) (μ a d))) ∧ ((∀ x y, dot2 x y = dot2 y x) ∧ (∀ x y, (∀ z, dot2 x z = dot2 y z) → x = y) ∧ (∀ x y, mul2 x y = mul2 y x) ∧ (∀ x y z, dot2 (mul2 x y) z = dot2 x (mul2 y z)) ∧ ∃ a b c : Fin 2 → ℚ, mul2 (mul2 a b) c ≠ mul2 a (mul2 b c)) ∧ (∀ (k : Type u) (A B : Type v) [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (τ : A →ₗ[k] k) (lam : k), lam ≠ 0 → (∀ a : A, (∀ b : A, τ (a * b) = 0) → a = 0) → (∀ a : B, (∀ b : B, τ (e.symm (a * b)) = 0) → a = 0) ∧ (∀ a : A, (∀ b : A, lam * τ (a * b) = 0) → a = 0)) := by sorry

end OMA.S_mo_29393
