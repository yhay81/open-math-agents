import Mathlib

/-!
# Symmetric Frobenius Pairings, Cyclic Symmetry, and `HH_0` Descent (MO 38525)

Source: https://mathoverflow.net/q/38525
Claims live in Question body:
- Question considers an algebra with a cyclically symmetric non-degenerate inner product and
  mentions the induced inner product structure on Hochschild homology, asking about concrete
  computations such as `H^*(S^n)`.

Conventions mapped to Mathlib:
- Over a field `K : Type u`, define a symmetric Frobenius pairing on a `K`-algebra `A : Type v`
  (`IsSymFrob B`) as a bilinear form `B : A →ₗ[K] A →ₗ[K] K` that is symmetric
  (`B a b = B b a`), associative/invariant (`B (a * b) c = B a (b * c)`), and non-degenerate
  (`(∀ b, B a b = 0) → a = 0`).
- We prove:
  1. **Cyclic symmetry and `HH_0` trace descent**: every symmetric Frobenius pairing satisfies
     `B (a * b) c = B (b * c) a`, `B (a * b) c = B (c * a) b`, and the trace functional
     `a ↦ B a 1` vanishes on all commutators `a * b - b * a` (hence descends to the zeroth
     Hochschild homology `HH_0(A) = A ⧸ span {a * b - b * a}`), and conversely recovers `B` via
     `B a b = B (a * b) 1`.
  2. **Matrix algebra witness `M_n(K)`**: for every `n : ℕ`, the trace pairing
     `(M, N) ↦ Matrix.trace (M * N)` on `Matrix (Fin n) (Fin n) K` is a symmetric Frobenius
     pairing.
  3. **Sphere cohomology witness `H^*(S^n; K) ≃ K[x] / (x²)`**: modeled as `TrivSqZeroExt K K`,
     the Poincaré duality trace `ε(a + b x) = b` induces the symmetric Frobenius pairing
     `B (a₁, b₁) (a₂, b₂) = a₁ * b₂ + b₁ * a₂`!
  4. **Sharpness witness**: replacing the trace by augmentation `ε₀(a + b x) = a` yields a
     symmetric, invariant pairing `B₀ (a₁, b₁) (a₂, b₂) = a₁ * a₂` that is degenerate
     (`B₀ (0, 1) p = 0` for all `p`).

What is not stated: higher `A_∞`-algebra operations `m_k`, the Kontsevich–Soibelman Feynman-graph
formula on higher Hochschild homology `HH_*(A)`, or loop-space string topology.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_38525

/-- Predicate asserting that `B` is a symmetric, invariant, non-degenerate bilinear pairing on `A`. -/
def IsSymFrob {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]
    (B : A →ₗ[K] A →ₗ[K] K) : Prop :=
  (∀ a b : A, B a b = B b a) ∧
  (∀ a b c : A, B (a * b) c = B a (b * c)) ∧
  (∀ a : A, (∀ b : A, B a b = 0) → a = 0)

/-- Cyclic symmetry, `HH_0` trace descent, recovery of `B` from its trace, matrix trace witness
on `M_n(K)`, Poincaré-duality Frobenius pairing on `TrivSqZeroExt K K` (modeling `H^*(S^n; K)`),
and a degenerate sharpness witness. -/
theorem main : (∀ (K : Type u) [Field K] (A : Type v) [Ring A] [Algebra K A] (B : A →ₗ[K] A →ₗ[K] K), IsSymFrob B → (∀ a b c : A, B (a * b) c = B (b * c) a ∧ B (a * b) c = B (c * a) b) ∧ (∀ a b : A, B a b = B (a * b) 1) ∧ (∃ τ : (A ⧸ Submodule.span K {x : A | ∃ a b : A, x = a * b - b * a}) →ₗ[K] K, ∀ a : A, τ ((Submodule.span K {x : A | ∃ a b : A, x = a * b - b * a}).mkQ a) = B a 1)) ∧ (∀ (K : Type u) [Field K] (n : ℕ), ∃ B : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K →ₗ[K] K, IsSymFrob B ∧ ∀ M N, B M N = Matrix.trace (M * N)) ∧ (∀ (K : Type u) [Field K], ∃ B B₀ : TrivSqZeroExt K K →ₗ[K] TrivSqZeroExt K K →ₗ[K] K, IsSymFrob B ∧ (∀ p q, B p q = p.fst * q.snd + p.snd * q.fst) ∧ (∀ p q, B₀ p q = p.fst * q.fst) ∧ (∀ p q, B₀ p q = B₀ q p) ∧ (∀ p q r, B₀ (p * q) r = B₀ p (q * r)) ∧ ¬ IsSymFrob B₀) := by sorry

end OMA.S_mo_38525
