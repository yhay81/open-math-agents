import Mathlib

/-!
# First- and Second-Order Differential Operators: Symbol Maps and `Sym²` Symmetry

Source: https://mathoverflow.net/questions/287168 (question body on the exact
sequences `0 → 𝒪_X → 𝒟¹(L) → 𝒯_X → 0` and `0 → 𝒟¹(L) → 𝒟²(L) → Sym² 𝒯_X → 0`).

For a commutative `K`-algebra `A`, define the commutator bracket
`ad D a := D.comp (LinearMap.mulLeft K a) - (LinearMap.mulLeft K a).comp D`
for any `K`-linear endomorphism `D : A →ₗ[K] A`:
1. Exactness at `𝒪_X` (`0 → A → 𝒟¹`): `∀ a : A, ad D a = 0` iff `D` is left
   multiplication by `D 1` (`∀ x, D x = D 1 * x`).
2. First-order symbol is a derivation: if `D ∈ 𝒟¹` (meaning `∀ a, ad D a` is
   left multiplication by `(ad D a) 1`), then `a ↦ (ad D a) 1` satisfies the
   Leibniz rule `σ₁(a * b) = a * σ₁(b) + b * σ₁(a)`!
3. Second-order symbol symmetry (`Sym² 𝒯_X`): for **every** `D : A →ₗ[K] A`
   and all `a, b : A`, `ad (ad D a) b = ad (ad D b) a` (Jacobi identity with
   `[L_a, L_b] = 0` in the commutative algebra `A`!).

What is not formalized: cohomology connecting homomorphisms `μ_L : H⁰(Sym² T_X) → H¹(T_X)`
or canonical bundle positivity conditions.

Credit: @yhay81
-/

namespace OMA.S_mo_287168

theorem main : ∀ (K A : Type) [CommRing K] [CommRing A] [Algebra K A], let ad : (A →ₗ[K] A) → A → (A →ₗ[K] A) := fun D a ↦ D.comp (Algebra.lmul K A a) - (Algebra.lmul K A a).comp D; (∀ D : A →ₗ[K] A, (∀ a : A, ad D a = 0) ↔ ∀ x : A, D x = D 1 * x) ∧ (∀ D : A →ₗ[K] A, (∀ a x : A, ad D a x = ad D a 1 * x) → ∀ a b : A, ad D (a * b) 1 = a * ad D b 1 + b * ad D a 1) ∧ (∀ (D : A →ₗ[K] A) (a b : A), ad (ad D a) b = ad (ad D b) a) := by sorry

end OMA.S_mo_287168
