import Mathlib

/-!
# Poincaré Duality Pairing: `V ≃ₗ Dual W`, Betti Symmetry, and Vanishing

Source: https://mathoverflow.net/questions/300184 (question body on affine
Lefschetz and Poincaré duality for syntomic cohomology over `k` of char `p > 0`).

1. Nondegenerate pairing equivalence: for any field `K`, finite-dimensional
   `K`-vector spaces `V, W`, and bilinear map `B : V →ₗ[K] (W →ₗ[K] K)` that is
   left- and right-nondegenerate (`(∀ w, B v w = 0) → v = 0` and
   `(∀ v, B v w = 0) → w = 0`), `B` induces a `K`-linear equivalence
   `V ≃ₗ[K] Module.Dual K W`, hence:
   - `Module.finrank K V = Module.finrank K W` (`b_i = b_{2n - i}`!).
   - `Subsingleton V ↔ Subsingleton W` (Lefschetz vanishing transfers via
     Poincaré duality!).
2. Non-symmetric failure witness: if `dim V < dim W`, no left-nondegenerate
   pairing `V →ₗ W →ₗ K` can also be right-nondegenerate.

What is not formalized: syntomic cohomology Poincaré duality or affine Lefschetz
for finite flat commutative `p`-power group schemes.

Credit: @yhay81
-/

namespace OMA.S_mo_300184

theorem main : ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (B : V →ₗ[K] (W →ₗ[K] K)), (∀ v : V, (∀ w : W, B v w = 0) → v = 0) → (∀ w : W, (∀ v : V, B v w = 0) → w = 0) → Nonempty (V ≃ₗ[K] Module.Dual K W) ∧ Module.finrank K V = Module.finrank K W ∧ (Subsingleton V ↔ Subsingleton W) := by sorry

end OMA.S_mo_300184
