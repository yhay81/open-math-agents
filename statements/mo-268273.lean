import Mathlib

/-!
# First Integral Group Homology `H₁(G, ℤ) ≅ G^ab` and Finite-Order Torsion

Source: https://mathoverflow.net/questions/268273

MathOverflow question 268273 asks whether there exist compact smooth GIT
quotients of linear actions on `ℂ^n` whose integral homology has nontrivial
torsion.

This statement formalizes the exact group-homology mechanism underlying
torsion in the integral homology of quotients by finite groups:
1. From the low-degree bar resolution of any group `G` with trivial `ℤ`
   coefficients (`C₁ = G →₀ ℤ`, `C₂ = (G × G) →₀ ℤ`, `∂₁ = 0`,
   `∂₂([g, h]) = [h] - [gh] + [g]`), the first integral group homology
   `H₁(G, ℤ) = C₁ ⧸ im(∂₂)` is canonically isomorphic as an additive group to
   the abelianization `Additive (Abelianization G)`.
2. For any finite group `G`, every element of `H₁(G, ℤ)` is torsion of order
   dividing `|G|` (in particular `H₁(G, ℤ)` is annihilated by `Nat.card G`).
3. Explicit nontrivial torsion examples: for every `m ≥ 2`,
   `H₁(Multiplicative (ZMod m), ℤ) ≃+ ZMod m` (giving nontrivial `m`-torsion),
   and for `G = Multiplicative (ZMod 2) × Multiplicative ℤ` (an Enriques-like
   `ℤ/2` extension of an infinite cyclic group), `H₁(G, ℤ)` is infinite yet
   contains a nonzero element of order `2`.

What is not stated: GIT quotients of linear actions on `ℂ^n`, smoothness or
compactness of complex algebraic varieties, or singular homology of quotient
manifolds beyond the algebraic identification `H₁(G, ℤ) ≅ G^ab`.

Credit: @yhay81
-/

namespace OMA.S_mo_268273

universe u

/-- Bar differential `∂₂ : ℤ[G × G] →ₗ[ℤ] ℤ[G]` sending `[g, h] ↦ [h] - [gh] + [g]`. -/
noncomputable def barD2 (G : Type u) [Group G] :
    ((G × G) →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun p : G × G =>
    Finsupp.single p.2 1 - Finsupp.single (p.1 * p.2) 1 + Finsupp.single p.1 1)

/-- The subgroup of 1-boundaries `B₁(G, ℤ) = im(∂₂) ⊆ ℤ[G]`. -/
noncomputable def B1 (G : Type u) [Group G] : AddSubgroup (G →₀ ℤ) :=
  (LinearMap.range (barD2 G)).toAddSubgroup

/-- First integral group homology `H₁(G, ℤ) = ℤ[G] ⧸ im(∂₂)`. -/
abbrev H1 (G : Type u) [Group G] : Type u :=
  (G →₀ ℤ) ⧸ B1 G

theorem main : (∀ (G : Type u) [Group G], Nonempty (H1 G ≃+ Additive (Abelianization G))) ∧ (∀ (G : Type u) [Group G] [Finite G] (x : H1 G), Nat.card G • x = 0) ∧ (∀ (m : ℕ), 2 ≤ m → Nonempty (H1 (Multiplicative (ZMod m)) ≃+ ZMod m)) ∧ (let G := Multiplicative (ZMod 2) × Multiplicative ℤ; Infinite (H1 G) ∧ ∃ x : H1 G, x ≠ 0 ∧ (2 : ℕ) • x = 0) := by sorry

end OMA.S_mo_268273
