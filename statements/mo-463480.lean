import Mathlib

/-!
# Symmetric monoidal structure on modules over a commutative ring A

Source: https://mathoverflow.net/q/463480 (question body).

The question considers a commutative algebra object `A` in a symmetric monoidal
model category `C` and notes that the category of `A`-modules inherits a
symmetric monoidal structure from the relative tensor product `- ⊗_A -`.

Conventions mapped to Mathlib:
- For any commutative ring `A : Type u` and `A`-modules `M, N, P : Type v`
  (`[AddCommGroup] [Module A]`), we verify the core symmetric monoidal
  coherence isomorphisms and hexagon/triangle laws for `TensorProduct A`:
  (1) symmetry involution: `TensorProduct.comm A N M ∘ₗ TensorProduct.comm A M N = id`,
  (2) associativity: `∃ α : (M ⊗[A] N) ⊗[A] P ≃ₗ[A] M ⊗[A] (N ⊗[A] P)` sending
      `(m ⊗ₜ n) ⊗ₜ p ↦ m ⊗ₜ (n ⊗ₜ p)`,
  (3) left and right unitors: `λ : A ⊗[A] M ≃ₗ[A] M` (`1 ⊗ₜ m ↦ m`) and
      `ρ : M ⊗[A] A ≃ₗ[A] M` (`m ⊗ₜ 1 ↦ m`),
  and (4) Mac Lane's triangle identity: for all `m : M` and `n : N`,
      `(TensorProduct.lTensor M (TensorProduct.lid A N)) (α ((m ⊗ₜ 1) ⊗ₜ n)) = (TensorProduct.rTensor N (TensorProduct.rid A M)) ((m ⊗ₜ 1) ⊗ₜ n)`.

Not formalized: combinatorial symmetric monoidal model categories,
`∞`-categories of modules (Higher Algebra 4.3.3.17 and 4.5.2.1), or
rectification of commutative algebra objects.

Credit: @yhay81
-/

namespace OMA.S_mo_463480

universe u v

theorem main : ∀ {A : Type u} [CommRing A] (M N P : Type v) [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module A M] [Module A N] [Module A P], (∀ x : TensorProduct A M N, (TensorProduct.comm A N M) ((TensorProduct.comm A M N) x) = x) ∧ (∃ α : TensorProduct A (TensorProduct A M N) P ≃ₗ[A] TensorProduct A M (TensorProduct A N P), ∀ (m : M) (n : N) (p : P), α (TensorProduct.tmul A (TensorProduct.tmul A m n) p) = TensorProduct.tmul A m (TensorProduct.tmul A n p)) ∧ (∃ (l : TensorProduct A A M ≃ₗ[A] M) (r : TensorProduct A M A ≃ₗ[A] M), (∀ m : M, l (TensorProduct.tmul A 1 m) = m) ∧ (∀ m : M, r (TensorProduct.tmul A m 1) = m)) ∧ (∀ (m : M) (n : N), (LinearMap.lTensor M (TensorProduct.lid A N).toLinearMap) ((TensorProduct.assoc A M A N) (TensorProduct.tmul A (TensorProduct.tmul A m (1 : A)) n)) = (LinearMap.rTensor N (TensorProduct.rid A M).toLinearMap) (TensorProduct.tmul A (TensorProduct.tmul A m (1 : A)) n)) := by sorry

end OMA.S_mo_463480
