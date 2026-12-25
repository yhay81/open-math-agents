import Mathlib

/-!
# Tate Class Dimension Bound and Semisimple Frobenius Pole Multiplicity

Source: https://mathoverflow.net/questions/345657 (question body on the
generalized Tate conjecture over finitely generated fields).

1. Cycle-class subspace bound: for any group `G` acting `K`-linearly on a
   finite-dimensional vector space `V` (modeling `H^{2r}_{ét}(X̄, ℚ_ℓ(r))`) and
   any linear cycle-class map `cl : NS →ₗ[K] V` whose image lies inside the
   `G`-fixed subspace `V^G := {v | ∀ g, ρ g v = v}`, we have
   `finrank (range cl) ≤ finrank V^G`, with equality iff `range cl = V^G`
   (the Tate conjecture statement!).
2. Semisimple eigenvalue multiplicity: for a diagonalizable endomorphism
   `F : (Fin d → K) →ₗ[K] (Fin d → K)` with diagonal entries `α : Fin d → K`
   (modeling `Frob_q` on `H^{2r}`) and target `q : K` (modeling `q^r`), the
   dimension of the `q`-eigenspace `ker(F - q • id)` equals the multiplicity
   `#{i : Fin d | α i = q}` of the root `t = q⁻¹` in `∏ (1 - α_i t)`.

What is not formalized: the Tate conjecture itself or generalizing Tate's
conjecture from finite fields to finitely generated fields.

Credit: @yhay81
-/

namespace OMA.S_mo_345657

theorem main : (∀ (K : Type) [Field K] (G : Type) [Group G] (V NS : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup NS] [Module K NS] (ρ : G →* (V ≃ₗ[K] V)) (cl : NS →ₗ[K] V), let VG : Submodule K V := { carrier := {v | ∀ g : G, ρ g v = v}, add_mem' := fun {a b} ha hb g ↦ by rw [map_add, ha g, hb g], zero_mem' := fun g ↦ map_zero (ρ g), smul_mem' := fun c {a} ha g ↦ by rw [map_smul, ha g] }; LinearMap.range cl ≤ VG → Module.finrank K (LinearMap.range cl) ≤ Module.finrank K VG ∧ (Module.finrank K (LinearMap.range cl) = Module.finrank K VG ↔ LinearMap.range cl = VG)) ∧ (∀ (K : Type) [Field K] [DecidableEq K] (d : ℕ) (α : Fin d → K) (q : K), let F : (Fin d → K) →ₗ[K] (Fin d → K) := { toFun := fun v i ↦ α i * v i, map_add' := fun u v ↦ funext fun i ↦ by simp [mul_add], map_smul' := fun c v ↦ funext fun i ↦ by simp [mul_left_comm] }; Module.finrank K (LinearMap.ker (F - q • LinearMap.id)) = (Finset.univ.filter (fun i : Fin d ↦ α i = q)).card) := by sorry

end OMA.S_mo_345657
