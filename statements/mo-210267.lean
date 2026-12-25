import Mathlib

/-!
# Pair fixed-point loci, character map ℤ → Hom(S¹, S¹), and ℤ ⊗_ℤ M ≅ M in S¹-equivariant elliptic cohomology

Source: https://mathoverflow.net/q/210267 (question body and comment [1]).

The question defines Grojnowski's stalkwise `S¹`-equivariant elliptic
cohomology via the pair fixed-point loci
`X^{e₁, e₂} := {x ∈ X | x e₁ = x ∧ x e₂ = x}` for `(e₁, e₂) ∈ S¹ × S¹ ≅ E`.
Comment [1] observes that for `G = T = S¹`, the character group
`Hom(S¹, S¹) = ℤ` collapses the construction via `ℤ ⊗_ℤ E = E`.

Conventions mapped to Mathlib:
- For any commutative group `G : Type u` acting on `X : Type v`
  (`[MulAction G X]`), define `fixedPair e₁ e₂ := {x : X | e₁ • x = x ∧ e₂ • x = x}`.
- We prove:
  (1) `fixedPair e₁ e₂` coincides with the fixed-point set of the subgroup
      `Subgroup.closure {e₁, e₂}` and with `fixedPoints (zpowers e₁) ∩ fixedPoints (zpowers e₂)`,
  (2) `fixedPair e₁ e₂` is `G`-invariant (`∀ g x, x ∈ fixedPair e₁ e₂ → g • x ∈ fixedPair e₁ e₂`),
  (3) `fixedPair (1 : G) 1 = Set.univ`,
  (4) the power characters `n ↦ (fun z : Circle ↦ z ^ n)` define an injective
      additive-to-multiplicative homomorphism of continuous characters on
      `Circle` (`z ^ (m + n) = z ^ m * z ^ n`, `Continuous (fun z : Circle ↦ z ^ n)`,
      and `Function.Injective (fun n : ℤ ↦ (fun z : Circle ↦ z ^ n))`),
  and (5) for every abelian group `M : Type u`, `ℤ ⊗[ℤ] M` is linearly
      equivalent to `M` (`∃ e : TensorProduct ℤ ℤ M ≃ₗ[ℤ] M, ∀ m, e (1 ⊗ₜ m) = m`).

Not formalized: elliptic curves over `ℂ` or `𝔽_p`, equivariant cohomology
sheaves, or derived elliptic cohomology over `M_ell`.

Credit: @yhay81
-/

namespace OMA.S_mo_210267

universe u v

def fixedPair {G : Type u} [CommGroup G] {X : Type v} [MulAction G X] (e₁ e₂ : G) : Set X :=
  {x : X | e₁ • x = x ∧ e₂ • x = x}

theorem main : (∀ {G : Type u} [CommGroup G] {X : Type v} [MulAction G X] (e₁ e₂ : G), fixedPair (X := X) e₁ e₂ = MulAction.fixedPoints (Subgroup.closure ({e₁, e₂} : Set G)) X ∧ fixedPair (X := X) e₁ e₂ = MulAction.fixedPoints (Subgroup.zpowers e₁) X ∩ MulAction.fixedPoints (Subgroup.zpowers e₂) X ∧ (∀ (g : G) (x : X), x ∈ fixedPair e₁ e₂ → g • x ∈ fixedPair e₁ e₂) ∧ fixedPair (X := X) (1 : G) 1 = Set.univ) ∧ ((∀ (m n : ℤ) (z : Circle), z ^ (m + n) = z ^ m * z ^ n) ∧ (∀ n : ℤ, Continuous (fun z : Circle ↦ z ^ n)) ∧ Function.Injective (fun n : ℤ ↦ (fun z : Circle ↦ z ^ n))) ∧ (∀ (M : Type u) [AddCommGroup M], ∃ e : TensorProduct ℤ ℤ M ≃ₗ[ℤ] M, ∀ m : M, e (TensorProduct.tmul ℤ (1 : ℤ) m) = m) := by sorry

end OMA.S_mo_210267
