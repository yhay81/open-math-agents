import Mathlib

/-!
# Cobordism Augmentation Base Change `Ω*(X) ⊗_𝕃 ℤ`: Quotient Functoriality

Source: https://mathoverflow.net/questions/481168 (question body recalling
Levine–Morel's isomorphism `CH*(X) ≅ Ω*(X) ⊗_𝕃 ℤ` along the augmentation
`𝕃 → ℤ` of the Lazard ring).

For any commutative ring `L` (modeling the Lazard ring `𝕃`) and surjective
ring homomorphism `ε : L →+* ℤ` (killing all positive-degree formal-group
coefficients) with augmentation ideal `I := RingHom.ker ε`:
1. `L ⧸ I` is ring-isomorphic to `ℤ` (`RingHom.quotientKerEquivOfSurjective`).
2. For any `L`-module `M` (modeling `Ω*(X)`), define the augmented quotient
   `aug M := M ⧸ (I • ⊤)`. Then every `L`-linear map `f : M →ₗ[L] N` induces a
   canonical `L`-linear map `aug f : M ⧸ (I • ⊤) →ₗ[L] N ⧸ (I • ⊤)` (via
   `Submodule.mapQ`) preserving surjectivity!
3. Any `L`-linear equivalence `e : M ≃ₗ[L] N` induces an equivalence
   `M ⧸ (I • ⊤) ≃ₗ[L] N ⧸ (I • ⊤)` (so `MGL^{2*,*} ≃ Ω*` yields
   `MGL^{2*,*} ⊗_𝕃 ℤ ≃ Ω* ⊗_𝕃 ℤ`!).

What is not formalized: Voevodsky's `MGL^{2*,*}(X) ≅ Ω*(X)` or `H^{2*,*}(X) ≅ CH*(X)`
in positive characteristic.

Credit: @yhay81
-/

namespace OMA.S_mo_481168

theorem main : ∀ (L : Type) [CommRing L] (ε : L →+* ℤ), Function.Surjective ε → let I : Ideal L := RingHom.ker ε; Nonempty ((L ⧸ I) ≃+* ℤ) ∧ (∀ (M N : Type) [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N] (f : M →ₗ[L] N), ∃ h : I • (⊤ : Submodule L M) ≤ (I • (⊤ : Submodule L N)).comap f, (Function.Surjective f → Function.Surjective (Submodule.mapQ _ _ f h))) ∧ (∀ (M N : Type) [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N] (_e : M ≃ₗ[L] N), Nonempty ((M ⧸ (I • (⊤ : Submodule L M))) ≃ₗ[L] (N ⧸ (I • (⊤ : Submodule L N))))) := by sorry

end OMA.S_mo_481168
