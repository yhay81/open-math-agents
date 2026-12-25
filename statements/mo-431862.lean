import Mathlib

/-!
# Bondal–Orlov Autoequivalence Group `Aut(X) ⋉ (Pic(X) × ℤ)` Structure

Source: https://mathoverflow.net/questions/431862 (question body recalling the
Bondal–Orlov theorem `Aut(D^b(X)) = Aut(X) ⋉ (Pic(X) ⊕ ℤ)` for Fano or
general-type varieties and cyclic `G`-actions).

1. Semidirect product realization: given groups `A` (modeling `Aut(X)`),
   `P` (modeling `Pic(X)`), and an action `φ : A →* MulAut P`, extend `φ`
   trivially to `P × Multiplicative ℤ` (`ψ a (p, k) := (φ a p, k)`). In the
   semidirect product `S := (P × Multiplicative ℤ) ⋊[ψ] A`:
   - shifts `((1, k), 1)` are strictly **central** in `S` (commuting with all
     of `Aut(X)` and `Pic(X)`!),
   - `A` embeds as a section of `SemidirectProduct.rightHom : S →* A`,
   - `P × Multiplicative ℤ` embeds injectively as `ker rightHom` (normal!).
2. Fixed subgroup under a group action `G →* MulAut E`: the invariants
   `{e : E | ∀ g, σ g e = e}` form a `Subgroup E`.

What is not formalized: Orlov's representability theorem for `G`-equivariant
derived categories or computing `Aut(D^b(X)^G)`.

Credit: @yhay81
-/

namespace OMA.S_mo_431862

theorem main : (∀ (A P : Type) [Group A] [CommGroup P] (φ : A →* MulAut P), let ψ : A →* MulAut (P × Multiplicative ℤ) := { toFun := fun a ↦ { toFun := fun pk ↦ (φ a pk.1, pk.2), invFun := fun pk ↦ ((φ a)⁻¹ pk.1, pk.2), left_inv := fun pk ↦ Prod.ext ((φ a).symm_apply_apply pk.1) rfl, right_inv := fun pk ↦ Prod.ext ((φ a).apply_symm_apply pk.1) rfl, map_mul' := fun x y ↦ Prod.ext (map_mul (φ a) x.1 y.1) rfl }, map_one' := MulEquiv.ext fun pk ↦ Prod.ext (by simp) rfl, map_mul' := fun a b ↦ MulEquiv.ext fun pk ↦ Prod.ext (by simp [MulAut.mul_apply]) rfl }; let S := (P × Multiplicative ℤ) ⋊[ψ] A; (∀ (k : Multiplicative ℤ) (s : S), (SemidirectProduct.inl ((1 : P), k) : S) * s = s * (SemidirectProduct.inl ((1 : P), k) : S)) ∧ (∀ a : A, SemidirectProduct.rightHom (SemidirectProduct.inr a : S) = a) ∧ (∀ s : S, s ∈ MonoidHom.ker (SemidirectProduct.rightHom : S →* A) ↔ ∃ pk : P × Multiplicative ℤ, s = SemidirectProduct.inl pk)) ∧ (∀ (G E : Type) [Group G] [Group E] (σ : G →* MulAut E), ∃ H : Subgroup E, ∀ e : E, e ∈ H ↔ ∀ g : G, σ g e = e) := by sorry

end OMA.S_mo_431862
