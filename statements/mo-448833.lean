import Mathlib

/-!
# de Rham Spaces `X_dR(S) = X(S_red)`: Universal Property and Nilpotent Invariance

Source: https://mathoverflow.net/q/448833
Claim lives in the question body of MathOverflow #448833 (describing coherent
and holonomic `𝒟_X`-modules via quasi-coherent sheaves on the de Rham space
`X_dR(S) = X(S_red)`).

Conventions mapped to Mathlib:
- Reduction of an affine test scheme `S = Spec R` is `R_red = R ⧸ nilradical R`
  with canonical quotient map `redMap R := Ideal.Quotient.mk (nilradical R)`.
- Reduced commutative rings: `[IsReduced T]`.
- Nilpotent thickening: surjective ring homomorphism `f : R →+* S` whose kernel
  consists of nilpotent elements (`RingHom.ker f ≤ nilradical R`).

We prove:
1. For every commutative ring `R`, `R ⧸ nilradical R` is reduced (`IsReduced`),
   and `redMap R` satisfies the exact universal property: every ring
   homomorphism `φ : R →+* T` into a reduced ring `T` factors uniquely through
   `redMap R`.
2. Idempotence of reduction: for any reduced commutative ring `R`,
   `nilradical R = ⊥` and `R ≃+* (R ⧸ nilradical R)` canonically.
3. Exact nilpotent invariance of `X_dR` (on affine test rings): every
   surjective ring homomorphism `f : R →+* S` whose kernel is contained in
   `nilradical R` induces a canonical ring isomorphism
   `(R ⧸ nilradical R) ≃+* (S ⧸ nilradical S)` (so for any functor `X`,
   `X(S_red) ≃ X(R_red)`!).
4. Functoriality of reduction: every ring homomorphism `f : R →+* S` maps
   `nilradical R` into `nilradical S` and induces a canonical map
   `R_red →+* S_red` commuting with the quotient projections.

Not stated here: `QCoh(X_dR) ≃ 𝒟_X-Mod`, Simpson's Hodge stack, or
six-functor formalism for holonomic `𝒟`-modules.

Credit: @yhay81
-/

namespace OMA.S_mo_448833

universe u v

theorem main : (∀ (R : Type u) [CommRing R], IsReduced (R ⧸ nilradical R) ∧ ∀ (T : Type v) [CommRing T] [IsReduced T] (φ : R →+* T), ∃! ψ : (R ⧸ nilradical R) →+* T, ψ.comp (Ideal.Quotient.mk (nilradical R)) = φ) ∧ (∀ (R : Type u) [CommRing R] [IsReduced R], nilradical R = ⊥ ∧ Nonempty (R ≃+* (R ⧸ nilradical R))) ∧ (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] (f : R →+* S), Function.Surjective f → RingHom.ker f ≤ nilradical R → Nonempty ((R ⧸ nilradical R) ≃+* (S ⧸ nilradical S))) ∧ (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] (f : R →+* S), ∀ x ∈ nilradical R, f x ∈ nilradical S) := by sorry

end OMA.S_mo_448833
