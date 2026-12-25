import Mathlib

/-!
# Cycle-Class Specialization Along Fibers: Lift Uniqueness and Kernel Intersection

Source: https://mathoverflow.net/questions/159044 (question body on finding a
global class `ξ ∈ H^{2p}(𝒳, ℤ)` pulling back to `[𝒵_t] ∈ H^{2p}(𝒳_t, ℤ)` for all
`t ∈ T`).

For any commutative ring `R`, `R`-module `H` (modeling `H^{2p}(𝒳)`), index type
`T`, family of `R`-modules `F : T → Type`, and pullback maps
`ρ : ∀ t, H →ₗ[R] F t`:
1. The common kernel `K := ⨅ t : T, LinearMap.ker (ρ t)` equals the kernel of the
   joint pullback map `H →ₗ[R] (∀ t, F t)`.
2. For any family of target classes `z : ∀ t, F t`, two global lifts `ξ₁, ξ₂ : H`
   (`∀ t, ρ t ξᵢ = z t`) differ by an element of `K`; conversely adding any
   `k ∈ K` to a lift gives another lift.
3. If there is a single fiber `t₀ : T` such that `∀ t, ker (ρ t₀) ≤ ker (ρ t)`,
   then `K = ker (ρ t₀)`.

What is not formalized: cohomological existence of global cycle-class lifts over
a singular base scheme `T`.

Credit: @yhay81
-/

namespace OMA.S_mo_159044

theorem main : ∀ (R T H : Type) [CommRing R] [AddCommGroup H] [Module R H] (F : T → Type) [∀ t, AddCommGroup (F t)] [∀ t, Module R (F t)] (ρ : ∀ t, H →ₗ[R] F t), let K : Submodule R H := ⨅ t : T, LinearMap.ker (ρ t); (∀ z : ∀ t, F t, ∀ ξ₁ ξ₂ : H, (∀ t, ρ t ξ₁ = z t) → (∀ t, ρ t ξ₂ = z t) → ξ₁ - ξ₂ ∈ K) ∧ (∀ z : ∀ t, F t, ∀ ξ k : H, (∀ t, ρ t ξ = z t) → k ∈ K → ∀ t, ρ t (ξ + k) = z t) ∧ (∀ t₀ : T, (∀ t : T, LinearMap.ker (ρ t₀) ≤ LinearMap.ker (ρ t)) → K = LinearMap.ker (ρ t₀)) := by sorry

end OMA.S_mo_159044
