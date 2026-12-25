import Mathlib

/-!
# The A_1 du Val Singularity, Its Z/2Z-Invariant Ring, and Minimal Resolution Atlas by Two A^2 Charts

Source: https://mathoverflow.net/q/336939
The question studies smooth varieties admitting an open affine atlas where every chart is
isomorphic to affine space A^d (such as total spaces of line bundles over P^1), and asks about
such affine-space covers for minimal resolutions of du Val singularities.

This formalization states the complete algebraic theory of the A_1 du Val singularity over any
field k with char k ≠ 2:
1. Coordinate ring isomorphism: defining A1Ring k = k[x, y, z] / (x*y - z^2), there is a
   k-algebra isomorphism A1Ring k ≃ₐ[k] evenPoly k, where evenPoly k is the subalgebra of
   k[u, v] of polynomials invariant under the involution σ : (u, v) ↦ (-u, -v) (equivalently
   polynomials supported on monomials of even total degree), sending x ↦ u^2, y ↦ v^2, z ↦ u*v.
2. Domain but non-UFD (hence singular): A1Ring k is an integral domain, the images of x, y, z
   are nonzero, non-unit, irreducible elements satisfying x * y = z * z, yet x does not divide z
   in A1Ring k, so A1Ring k is not a UniqueFactorizationMonoid.
3. Minimal resolution atlas by two copies of A^2 (total space of O_{P^1}(-2)):
   - Chart morphisms φ_0 : A1Ring k →ₐ[k] k[s_0, t_0] (x ↦ s_0, z ↦ s_0*t_0, y ↦ s_0*t_0^2) and
     φ_1 : A1Ring k →ₐ[k] k[s_1, t_1] (x ↦ s_1*t_1^2, z ↦ s_1*t_1, y ↦ s_1) are both injective.
   - Overlap gluing: there is a k-algebra isomorphism
     τ : Localization.Away (X 1 : k[s_0, t_0]) ≃ₐ[k] Localization.Away (X 1 : k[s_1, t_1])
     sending s_0 ↦ s_1*t_1^2 and t_0 ↦ t_1^(-1) (with inverse s_1 ↦ s_0*t_0^2, t_1 ↦ t_0^(-1)),
     intertwining the localized chart morphisms φ_0 and φ_1.
   - Blow-down away from the origin: after inverting x, φ_0 induces a k-algebra isomorphism
     Localization.Away x ≃ₐ[k] Localization.Away (X 0 : k[s_0, t_0]) (and symmetrically for y
     and φ_1).
   - Exceptional divisor P^1: the quotients k[s_0, t_0]/(s_0) and k[s_1, t_1]/(s_1) are each
     isomorphic to k[t], with τ reducing to t_0 ↦ t_1^(-1) on k[t_0, t_0^(-1)] ≃ k[t_1, t_1^(-1)].

Not formalized: higher ADE (D_n, E_6, E_7, E_8) minimal resolutions or the general conjecture on
smooth projective rational varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_336939

/-- Defining ideal `(x * y - z^2)` of the `A_1` du Val singularity in `k[x, y, z]`. -/
noncomputable def a1Ideal (k : Type) [Field k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span { MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2 }

/-- Coordinate ring `k[x, y, z] / (x * y - z^2)` of the `A_1` singularity. -/
abbrev A1Ring (k : Type) [Field k] : Type :=
  MvPolynomial (Fin 3) k ⧸ a1Ideal k

/-- Sign involution `(u, v) ↦ (-u, -v)` on `k[u, v]`. -/
noncomputable def signInv (k : Type) [Field k] :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval fun i : Fin 2 => -(MvPolynomial.X i)

/-- The `ℤ/2ℤ`-invariant subalgebra `k[u, v]^{ℤ/2ℤ}`. -/
noncomputable def evenPoly (k : Type) [Field k] : Subalgebra k (MvPolynomial (Fin 2) k) where
  carrier := { p | signInv k p = p }
  mul_mem' ha hb := by show signInv k _ = _; rw [map_mul, ha, hb]
  one_mem' := by show signInv k 1 = 1; exact map_one _
  add_mem' ha hb := by show signInv k _ = _; rw [map_add, ha, hb]
  zero_mem' := by show signInv k 0 = 0; exact map_zero _
  algebraMap_mem' r := by show signInv k (algebraMap k _ r) = algebraMap k _ r; exact AlgHom.commutes _ r

/-- Generators `x, y, z` in `A1Ring k`. -/
noncomputable def a1Gen (k : Type) [Field k] (i : Fin 3) : A1Ring k :=
  Ideal.Quotient.mk (a1Ideal k) (MvPolynomial.X i)

theorem main : ∀ (k : Type) [Field k], (2 : k) ≠ 0 → (∃ e : A1Ring k ≃ₐ[k] evenPoly k, (e (a1Gen k 0)).val = MvPolynomial.X 0 ^ 2 ∧ (e (a1Gen k 1)).val = MvPolynomial.X 1 ^ 2 ∧ (e (a1Gen k 2)).val = MvPolynomial.X 0 * MvPolynomial.X 1 ∧ ∀ p : MvPolynomial (Fin 2) k, p ∈ evenPoly k ↔ ∀ d : Fin 2 →₀ ℕ, Odd (d 0 + d 1) → p.coeff d = 0) ∧ IsDomain (A1Ring k) ∧ (let x := a1Gen k 0; let y := a1Gen k 1; let z := a1Gen k 2; Irreducible x ∧ Irreducible y ∧ Irreducible z ∧ x * y = z * z ∧ ¬ (x ∣ z) ∧ ¬ (UniqueFactorizationMonoid (A1Ring k))) ∧ (∃ (φ0 φ1 : A1Ring k →ₐ[k] MvPolynomial (Fin 2) k) (τ : Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ≃ₐ[k] Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)), φ0 (a1Gen k 0) = MvPolynomial.X 0 ∧ φ0 (a1Gen k 1) = MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 ∧ φ0 (a1Gen k 2) = MvPolynomial.X 0 * MvPolynomial.X 1 ∧ φ1 (a1Gen k 0) = MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 ∧ φ1 (a1Gen k 1) = MvPolynomial.X 0 ∧ φ1 (a1Gen k 2) = MvPolynomial.X 0 * MvPolynomial.X 1 ∧ Function.Injective φ0 ∧ Function.Injective φ1 ∧ algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (MvPolynomial.X 0) = τ (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2)) ∧ τ (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (MvPolynomial.X 0)) = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) ∧ τ (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (MvPolynomial.X 1)) * algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (MvPolynomial.X 1) = 1 ∧ (∀ r : A1Ring k, τ (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (φ0 r)) = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (φ1 r)) ∧ (∃ ψ0 : Localization.Away (a1Gen k 0) ≃ₐ[k] Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k), ∀ r : A1Ring k, ψ0 (algebraMap (A1Ring k) (Localization.Away (a1Gen k 0)) r) = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) (φ0 r)) ∧ (∃ ψ1 : Localization.Away (a1Gen k 1) ≃ₐ[k] Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k), ∀ r : A1Ring k, ψ1 (algebraMap (A1Ring k) (Localization.Away (a1Gen k 1)) r) = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) (φ1 r)) ∧ Nonempty ((MvPolynomial (Fin 2) k ⧸ (Ideal.span { MvPolynomial.X 0 } : Ideal (MvPolynomial (Fin 2) k))) ≃ₐ[k] Polynomial k)) := by sorry

end OMA.S_mo_336939
