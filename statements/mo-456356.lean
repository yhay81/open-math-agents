import Mathlib

/-!
# Isotropic vs Lagrangian subspaces for a nondegenerate symplectic form

Source: https://mathoverflow.net/q/456356 (question body).

In proving that the exceptional locus `E` of a symplectic contraction is
Lagrangian, the question observes that `E` is automatically isotropic and is
Lagrangian iff its dimension attains the lower bound `(1/2) dim M`.

Conventions mapped to Mathlib:
- `V : Type u` is a finite-dimensional vector space over a field `k : Type v`
  equipped with a bilinear form `ω : V →ₗ[k] V →ₗ[k] k` that is alternating
  (`∀ v : V, ω v v = 0`) and nondegenerate (`∀ v : V, (∀ w : V, ω w v = 0) → v = 0`).
- `sympOrth ω W` is the symplectic orthogonal `{v : V | ∀ w ∈ W, ω w v = 0}`.
- We prove: (1) `finrank k W + finrank k (sympOrth ω W) = finrank k V`,
  (2) if `W` is isotropic (`W ≤ sympOrth ω W`), then `2 * finrank k W ≤ finrank k V`,
  (3) an isotropic subspace `W` is Lagrangian (`W = sympOrth ω W`) iff
  `finrank k V ≤ 2 * finrank k W` (equivalently `2 * finrank k W = finrank k V`),
  and (4) if a Lagrangian subspace exists, then `Even (finrank k V)`.

Not formalized: holomorphic symplectic contractions, minimal model program,
or existence of rational curves in `E`.

Credit: @yhay81
-/

namespace OMA.S_mo_456356

universe u v

def sympOrth {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    (ω : V →ₗ[k] V →ₗ[k] k) (W : Submodule k V) : Submodule k V where
  carrier := {v | ∀ w ∈ W, ω w v = 0}
  add_mem' ha hb w hw := by rw [map_add, ha w hw, hb w hw, add_zero]
  zero_mem' w _ := map_zero (ω w)
  smul_mem' c _ ha w hw := by rw [map_smul, ha w hw, smul_zero]

theorem main : ∀ {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ω : V →ₗ[k] V →ₗ[k] k), (∀ v : V, ω v v = 0) → (∀ v : V, (∀ w : V, ω w v = 0) → v = 0) → ∀ (W : Submodule k V), (Module.finrank k W + Module.finrank k (sympOrth ω W) = Module.finrank k V) ∧ (W ≤ sympOrth ω W → 2 * Module.finrank k W ≤ Module.finrank k V) ∧ (W ≤ sympOrth ω W → (W = sympOrth ω W ↔ Module.finrank k V ≤ 2 * Module.finrank k W)) ∧ (W = sympOrth ω W → Even (Module.finrank k V)) := by sorry

end OMA.S_mo_456356
