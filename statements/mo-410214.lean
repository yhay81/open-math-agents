import Mathlib

/-!
# Rigid Tensor Categories of Pure Motives: Dualizability, Traces, and Hodge Cycles

Source: https://mathoverflow.net/q/410214 (question body and comments C1–C3).

The question compares Deligne's category of pure motives based on Hodge cycles with
Voevodsky's category of mixed motives based on algebraic cycles, noting that both are
rigid tensor categories and asking about Hodge realizations and the Hodge conjecture.

We formalize the exact rigid-tensor and Hodge-cycle linear algebra underlying motives:
1. **Rigid tensor invariants on finite-dimensional `K`-vector spaces:**
   for any field `K` and finite-dimensional `K`-vector spaces `V, W`:
   - **tensor product rank multiplicativity:** `finrank K (V ⊗[K] W) = finrank K V * finrank K W`,
   - **dual rank preservation:** `finrank K (Module.Dual K V) = finrank K V`,
   - **reflexivity (double-dual isomorphism):** `Nonempty (V ≃ₗ[K] Module.Dual K (Module.Dual K V))`,
   - **categorical dimension = trace of identity:** `LinearMap.trace K V LinearMap.id = (finrank K V : K)`,
   - **multiplicativity of traces (Künneth / Lefschetz):** for `f : V →ₗ[K] V` and
     `g : W →ₗ[K] W`, `trace (TensorProduct.map f g) = trace f * trace g`!
2. **Hodge-cycle weight parity & algebraic-vs-Hodge inclusion criterion:**
   - a pure Hodge class of bidegree `(p, q)` and weight `w = p + q` invariant under
     conjugation / Deligne-torus type `(p = q)` forces **`Even w`** (`w = 2 * p`),
   - for any inclusion of subspaces `A ≤ H` (algebraic cycles `⊆` Hodge cycles) inside a
     finite-dimensional space `V`, **`A = H ↔ finrank K A = finrank K H`**,
   - for any linear realization map `R : U →ₗ[K] V` with `LinearMap.ker R = ⊥` (faithful
     realization!), `R u = 0 ↔ u = 0`!

Not formalized: Deligne's absolute Hodge cycles, Voevodsky's triangulated category `DM`,
or the Hodge conjecture itself.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_410214

open scoped TensorProduct

theorem main : ∀ (K : Type u) [Field K] (U V W : Type u) [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (f : V →ₗ[K] V) (g : W →ₗ[K] W) (A H : Submodule K V) (R : U →ₗ[K] V) (u : U) (p q w : ℕ), (Module.finrank K (V ⊗[K] W) = Module.finrank K V * Module.finrank K W) ∧ (Module.finrank K (Module.Dual K V) = Module.finrank K V) ∧ Nonempty (V ≃ₗ[K] Module.Dual K (Module.Dual K V)) ∧ (LinearMap.trace K V LinearMap.id = (Module.finrank K V : K)) ∧ (LinearMap.trace K (V ⊗[K] W) (TensorProduct.map f g) = LinearMap.trace K V f * LinearMap.trace K W g) ∧ (w = p + q → p = q → Even w) ∧ (A ≤ H → (A = H ↔ Module.finrank K A = Module.finrank K H)) ∧ (LinearMap.ker R = ⊥ → (R u = 0 ↔ u = 0)) := by sorry

end OMA.S_mo_410214
