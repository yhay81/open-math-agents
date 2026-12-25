import Mathlib

/-!
# Linear Independence of Distinct Character Eigenspaces `V_χ`

Source: https://mathoverflow.net/questions/485323 (question body decomposing
`E(K^ab)_special ⊗ ℂ` into `χ`-parts under characters `χ : Gal(K^ab/K) → ℂˣ`).

For any commutative group `G` acting `ℂ`-linearly on a complex vector space
`V` via `ρ : G →* (V ≃ₗ[ℂ] V)`, define the `χ`-eigenspace for `χ : G →* ℂˣ` by
`V_χ := {v : V | ∀ g : G, ρ g v = (χ g : ℂ) • v}`:
1. Every `V_χ` is a `Submodule ℂ V`.
2. Distinct characters have disjoint eigenspaces (`χ₁ ≠ χ₂ → V_{χ₁} ⊓ V_{χ₂} = ⊥`).
3. Direct-sum independence: for any finite set `S : Finset (G →* ℂˣ)` and
   vectors `f : (G →* ℂˣ) → V` with `∀ χ ∈ S, f χ ∈ V_χ`,
   `∑ χ ∈ S, f χ = 0 → ∀ χ ∈ S, f χ = 0`.

What is not formalized: computing when `rank E(K^ab)_special = ∞` or proving
finiteness of `E(K^ab)_special,tor` for elliptic curves over `ℚ`.

Credit: @yhay81
-/

namespace OMA.S_mo_485323

theorem main : ∀ (G V : Type) [CommGroup G] [AddCommGroup V] [Module ℂ V] (ρ : G →* (V ≃ₗ[ℂ] V)), (∀ χ : G →* ℂˣ, ∃ W : Submodule ℂ V, ∀ v : V, v ∈ W ↔ ∀ g : G, ρ g v = (χ g : ℂ) • v) ∧ (∀ (S : Finset (G →* ℂˣ)) (f : (G →* ℂˣ) → V), (∀ χ ∈ S, ∀ g : G, ρ g (f χ) = (χ g : ℂ) • f χ) → ∑ χ ∈ S, f χ = 0 → ∀ χ ∈ S, f χ = 0) := by sorry

end OMA.S_mo_485323
