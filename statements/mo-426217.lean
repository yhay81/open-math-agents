import Mathlib

/-!
# Hopf Algebra Structure and Quantum Casimir of U_q(sl_2)

Source: https://mathoverflow.net/q/426217
The question asks how to define the Jimbo-Lusztig quantum group U_q(g) as a Hopf algebra without
writing out all generators and relations, recalling that the standard definition is given by
generators E, F, K, K^{-1} and relations together with its Hopf structure.

This formalization constructs the standard Jimbo-Lusztig Hopf algebra U_q(sl_2) over any field k
with parameter q ∈ kˣ satisfying q^2 ≠ 1 as the RingQuot of the free k-algebra on four generators
E, F, K, Ki by the relations:
  K * Ki = 1,  Ki * K = 1,  K * E = q^2 E * K,  K * F = q^(-2) F * K,
  E * F - F * E = (K - Ki) / (q - q^(-1)),
and proves:
1. Existence of the Hopf algebra structure maps:
   - counit ε : U_q(sl_2) →ₐ[k] k with ε(E)=ε(F)=0, ε(K)=ε(Ki)=1;
   - coproduct Δ : U_q(sl_2) →ₐ[k] U_q(sl_2) ⊗_k U_q(sl_2) with
     Δ(E)=E⊗K+1⊗E, Δ(F)=F⊗1+Ki⊗F, Δ(K)=K⊗K, Δ(Ki)=Ki⊗Ki;
   - antipode S : U_q(sl_2) →ₐ[k] U_q(sl_2)ᵐᵒᵖ with
     S(E)=-E*Ki, S(F)=-K*F, S(K)=Ki, S(Ki)=K.
2. Coassociativity (Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ, left and right counitality, and the left and
   right antipode identities on all four generators (and hence on the entire algebra).
3. The square of the antipode is inner conjugation by K: S^2(x) = K * x * Ki for all x ∈ U_q(sl_2)
   (in particular S^2(E) = q^2 E and S^2(F) = q^(-2) F).
4. The quantum Casimir element C = F * E + (q K + q^(-1) Ki) / (q - q^(-1))^2 equals
   E * F + (q^(-1) K + q Ki) / (q - q^(-1))^2 and lies in the center of U_q(sl_2).
5. Non-triviality and non-involutivity of S: via the 2-dimensional standard representation
   ρ : U_q(sl_2) →ₐ[k] M_2(k), E ≠ 0, K ≠ Ki, and whenever q^4 ≠ 1 we have S^2 ≠ id.

Not formalized: Tannakian / Drinfeld-double reconstruction of U_q(g) without generators and
relations, or higher-rank quantum groups.

Credit: @yhay81
-/

namespace OMA.S_mo_426217

open scoped TensorProduct

/-- Generators of `U_q(sl_2)`. -/
inductive Gen : Type
  | E | F | K | Ki
  deriving DecidableEq

/-- Defining relations of `U_q(sl_2)` over a field `k` with `q : kˣ`, `q^2 ≠ 1`. -/
inductive UqRel (k : Type) [Field k] (q : kˣ) :
    FreeAlgebra k Gen → FreeAlgebra k Gen → Prop
  | K_Ki : UqRel k q (FreeAlgebra.ι k .K * FreeAlgebra.ι k .Ki) 1
  | Ki_K : UqRel k q (FreeAlgebra.ι k .Ki * FreeAlgebra.ι k .K) 1
  | KE : UqRel k q (FreeAlgebra.ι k .K * FreeAlgebra.ι k .E)
      ((q : k) ^ 2 • (FreeAlgebra.ι k .E * FreeAlgebra.ι k .K))
  | KF : UqRel k q (FreeAlgebra.ι k .K * FreeAlgebra.ι k .F)
      ((((q⁻¹ : kˣ) : k) ^ 2) • (FreeAlgebra.ι k .F * FreeAlgebra.ι k .K))
  | EF : UqRel k q (FreeAlgebra.ι k .E * FreeAlgebra.ι k .F - FreeAlgebra.ι k .F * FreeAlgebra.ι k .E)
      (((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (FreeAlgebra.ι k .K - FreeAlgebra.ι k .Ki))

/-- The quantum enveloping algebra `U_q(sl_2)`. -/
abbrev UqSL2 (k : Type) [Field k] (q : kˣ) : Type := RingQuot (UqRel k q)

/-- Canonical generator image in `U_q(sl_2)`. -/
def uqGen {k : Type} [Field k] (q : kˣ) (g : Gen) : UqSL2 k q :=
  RingQuot.mkAlgHom k (UqRel k q) (FreeAlgebra.ι k g)

/-- Quantum Casimir element `F E + (q K + q⁻¹ K⁻¹) / (q - q⁻¹)^2`. -/
def qCasimir {k : Type} [Field k] (q : kˣ) : UqSL2 k q :=
  let c := ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ ^ 2
  uqGen q .F * uqGen q .E + c • ((q : k) • uqGen q .K + ((q⁻¹ : kˣ) : k) • uqGen q .Ki)

theorem main : ∀ (k : Type) [Field k] (q : kˣ), (q : k) ^ 2 ≠ 1 → ∃ (ε : UqSL2 k q →ₐ[k] k) (Δ : UqSL2 k q →ₐ[k] TensorProduct k (UqSL2 k q) (UqSL2 k q)) (S : UqSL2 k q →ₐ[k] (UqSL2 k q)ᵐᵒᵖ), ε (uqGen q .E) = 0 ∧ ε (uqGen q .F) = 0 ∧ ε (uqGen q .K) = 1 ∧ ε (uqGen q .Ki) = 1 ∧ Δ (uqGen q .E) = uqGen q .E ⊗ₜ[k] uqGen q .K + 1 ⊗ₜ[k] uqGen q .E ∧ Δ (uqGen q .F) = uqGen q .F ⊗ₜ[k] 1 + uqGen q .Ki ⊗ₜ[k] uqGen q .F ∧ Δ (uqGen q .K) = uqGen q .K ⊗ₜ[k] uqGen q .K ∧ Δ (uqGen q .Ki) = uqGen q .Ki ⊗ₜ[k] uqGen q .Ki ∧ MulOpposite.unop (S (uqGen q .E)) = -(uqGen q .E * uqGen q .Ki) ∧ MulOpposite.unop (S (uqGen q .F)) = -(uqGen q .K * uqGen q .F) ∧ MulOpposite.unop (S (uqGen q .K)) = uqGen q .Ki ∧ MulOpposite.unop (S (uqGen q .Ki)) = uqGen q .K ∧ (∀ x : UqSL2 k q, TensorProduct.assoc k _ _ _ ((Algebra.TensorProduct.map Δ (AlgHom.id k _)) (Δ x)) = (Algebra.TensorProduct.map (AlgHom.id k _) Δ) (Δ x)) ∧ (∀ x : UqSL2 k q, Algebra.TensorProduct.lid k _ ((Algebra.TensorProduct.map ε (AlgHom.id k _)) (Δ x)) = x ∧ Algebra.TensorProduct.rid k k _ ((Algebra.TensorProduct.map (AlgHom.id k _) ε) (Δ x)) = x) ∧ (let sLin : UqSL2 k q →ₗ[k] UqSL2 k q := (MulOpposite.opLinearEquiv k).symm.toLinearMap.comp S.toLinearMap; (∀ g : Gen, LinearMap.mul' k (UqSL2 k q) (TensorProduct.map sLin LinearMap.id (Δ (uqGen q g))) = algebraMap k _ (ε (uqGen q g)) ∧ LinearMap.mul' k (UqSL2 k q) (TensorProduct.map LinearMap.id sLin (Δ (uqGen q g))) = algebraMap k _ (ε (uqGen q g))) ∧ (∀ x : UqSL2 k q, sLin (sLin x) = uqGen q .K * x * uqGen q .Ki) ∧ sLin (sLin (uqGen q .E)) = (q : k) ^ 2 • uqGen q .E ∧ sLin (sLin (uqGen q .F)) = (((q⁻¹ : kˣ) : k) ^ 2) • uqGen q .F ∧ qCasimir q = uqGen q .E * uqGen q .F + (((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ ^ 2) • (((q⁻¹ : kˣ) : k) • uqGen q .K + (q : k) • uqGen q .Ki) ∧ (∀ x : UqSL2 k q, qCasimir q * x = x * qCasimir q) ∧ uqGen q .E ≠ 0 ∧ uqGen q .K ≠ uqGen q .Ki ∧ ((q : k) ^ 4 ≠ 1 → sLin (sLin (uqGen q .E)) ≠ uqGen q .E)) := by sorry

end OMA.S_mo_426217
