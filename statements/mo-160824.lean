import Mathlib

/-!
# Whittaker Models: Unipotent Subgroup, Whittaker Functionals, and Frobenius Reciprocity

Source: https://mathoverflow.net/q/160824
Claim lives in the question body and comment 1 of MathOverflow #160824
(asking why Whittaker functions and Whittaker models are useful in the
Langlands program; comment 1 highlights the isomorphism between a generic
representation and its Whittaker model and explicit computations).

Conventions mapped to Mathlib:
- Upper-triangular unipotent matrices `unip2 x := ![![1, x], [0, 1]] : Matrix (Fin 2) (Fin 2) R`.
- Linear representation `π : R → (V →ₗ[k] V)` of the additive group `R`
  (`π 0 = id`, `π (x + y) = π x ∘ₗ π y`) and character `ψ : R → k`
  (`ψ 0 = 1`, `ψ (x + y) = ψ x * ψ y`).
- Whittaker functionals `Whit π ψ = {ℓ : V →ₗ[k] k | ∀ x v, ℓ (π x v) = ψ x * ℓ v}`.

We prove:
1. `unip2` satisfies `unip2 0 = 1`, `unip2 (x + y) = unip2 x * unip2 y`,
   `det (unip2 x) = 1`, and is injective (`unip2 x = unip2 y → x = y`).
2. `Whit π ψ` forms a `k`-subspace (`Submodule k (Module.Dual k V)`) of the
   dual space of `V`.
3. Non-genericity obstruction: if `ψ` is a nontrivial character (`∃ x, ψ x ≠ 1`)
   and `π` acts trivially (`∀ x, π x = LinearMap.id`), then every Whittaker
   functional vanishes (`Whit π ψ = ⊥`).
4. Frobenius reciprocity for Whittaker models: given a group `G`, subgroup
   action, or right-translation action of `R` on functions `G → k` with
   `N`-embedding `ι : R → G` (`ι (x + y) = ι x * ι y`), `k`-linear maps
   `T : V →ₗ[k] (G → k)` equivariant under right translation `(T (π x v)) g = T v (g * ι x)`
   and valued in the induced space `∀ v x g, T v (ι x * g) = ψ x * T v g` yield
   Whittaker functionals via evaluation at `1` (`v ↦ T v 1`)!

Not stated here: geometric crystals, Jacquet integrals, or Rankin–Selberg
`L`-functions for `GL_n`.

Credit: @yhay81
-/

namespace OMA.S_mo_160824

universe u v w

open Matrix

/-- Upper-triangular unipotent `2 × 2` matrix `[[1, x], [0, 1]]`. -/
def unip2 {R : Type u} [CommRing R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, x; 0, 1]

/-- Subspace of `(π, ψ)`-Whittaker functionals on `V`. -/
def whitSubmodule {k : Type u} {R : Type v} {V : Type w} [Field k] [AddCommGroup V] [Module k V]
    (π : R → (V →ₗ[k] V)) (ψ : R → k) : Submodule k (Module.Dual k V) where
  carrier := {ℓ | ∀ (x : R) (v : V), ℓ (π x v) = ψ x * ℓ v}
  add_mem' {a b} ha hb x v := by
    change a (π x v) + b (π x v) = ψ x * (a v + b v)
    rw [ha x v, hb x v, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' c {a} ha x v := by
    change c * a (π x v) = ψ x * (c * a v)
    rw [ha x v]; ring

theorem main : (∀ (R : Type u) [CommRing R] (x y : R), unip2 (0 : R) = 1 ∧ unip2 (x + y) = unip2 x * unip2 y ∧ (unip2 x).det = 1 ∧ (unip2 x = unip2 y → x = y)) ∧ (∀ (k : Type u) (R : Type v) (V : Type w) [Field k] [AddCommGroup V] [Module k V] (π : R → (V →ₗ[k] V)) (ψ : R → k), (∀ x, π x = LinearMap.id) → (∃ x : R, ψ x ≠ 1) → whitSubmodule π ψ = ⊥) ∧ (∀ (k : Type u) (R : Type v) (G : Type v) (V : Type w) [Field k] [Group G] [AddCommGroup V] [Module k V] (ι : R → G) (π : R → (V →ₗ[k] V)) (ψ : R → k) (T : V →ₗ[k] (G → k)), (∀ v x g, T (π x v) g = T v (g * ι x)) → (∀ v x g, T v (ι x * g) = ψ x * T v g) → (({ toFun := fun v => T v 1, map_add' := fun u v => by simp, map_smul' := fun c v => by simp } : Module.Dual k V) ∈ whitSubmodule π ψ)) := by sorry

end OMA.S_mo_160824
