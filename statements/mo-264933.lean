import Mathlib

/-!
# Johnson Filtration of Aut(G), Normality, Descending Chain, and Torelli Subgroup

Source: https://mathoverflow.net/q/264933 (question body).

The question discusses the level-`k` Johnson filtration `Mod_g[k]` of the
mapping class group and the `k`-th Torelli space (quotient of Teichmuller
space by `Mod_g[k]`).

We formalize the exact group-theoretic Johnson filtration for any group `G`
(modeling `π_1(Σ_g)`):
1. Lower central series `lcs G 0 = ⊤`, `lcs G (k + 1) = ⁅lcs G k, ⊤⁆`:
   every term `lcs G k` is a characteristic subgroup (fixed by every
   `φ : G ≃* G`) and forms a descending chain `lcs G (k + 1) ≤ lcs G k`,
   with `lcs G 1 = commutator G`.
2. Johnson filtration `johnsonSubgroup G k ≤ G ≃* G`, defined as the set of
   automorphisms `φ` satisfying `∀ g : G, g⁻¹ * φ g ∈ lcs G k` (i.e., acting
   trivially on the `k`-th nilpotent quotient `G / Γ_k(G)`):
   - Every `johnsonSubgroup G k` is a `Subgroup` and is **normal** in `G ≃* G`.
   - The filtration is descending: `johnsonSubgroup G (k + 1) ≤ johnsonSubgroup G k`.
   - For `k = 0`, `johnsonSubgroup G 0 = ⊤`.
   - For `k = 1`, every `φ ∈ johnsonSubgroup G 1` acts trivially on the
     abelianization `Abelianization G` (`Abelianization.of (φ g) = Abelianization.of g`),
     the exact defining property of the Torelli subgroup!

Not stated: Teichmuller space, mapping class groups `Mod_g` of closed surfaces,
Johnson homomorphisms, and embedded families of curves over Torelli space.

Credit: @yhay81
-/

namespace OMA.S_mo_264933

universe u

/-- Lower central series `Γ_0(G) = G`, `Γ_{k+1}(G) = [Γ_k(G), G]`. -/
def lcs (G : Type u) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | k + 1 => ⁅lcs G k, (⊤ : Subgroup G)⁆

/-- Level-`k` Johnson filtration subgroup of `G ≃* G`: automorphisms trivial mod `lcs G k`. -/
def johnsonSubgroup (G : Type u) [Group G] (k : ℕ) : Subgroup (G ≃* G) where
  carrier := { φ | ∀ g : G, g⁻¹ * φ g ∈ lcs G k }
  one_mem' g := by simp
  mul_mem' {φ ψ} hφ hψ g := by
    have h1 : g⁻¹ * ψ g ∈ lcs G k := hψ g
    have h2 : (ψ g)⁻¹ * φ (ψ g) ∈ lcs G k := hφ (ψ g)
    have hprod : (g⁻¹ * ψ g) * ((ψ g)⁻¹ * φ (ψ g)) = g⁻¹ * (φ * ψ) g := by
      change (g⁻¹ * ψ g) * ((ψ g)⁻¹ * φ (ψ g)) = g⁻¹ * φ (ψ g)
      group
    rw [← hprod]
    exact (lcs G k).mul_mem h1 h2
  inv_mem' {φ} hφ g := by
    have h := hφ (φ⁻¹ g)
    have hinv : ((φ⁻¹ g)⁻¹ * φ (φ⁻¹ g))⁻¹ = g⁻¹ * φ⁻¹ g := by
      rw [show φ (φ⁻¹ g) = g from φ.apply_symm_apply g]
      group
    rw [← hinv]
    exact (lcs G k).inv_mem h

theorem main : ∀ (G : Type u) [Group G] (k : ℕ), (∀ φ : G ≃* G, (lcs G k).map φ.toMonoidHom = lcs G k) ∧ (∀ k : ℕ, lcs G (k + 1) ≤ lcs G k) ∧ (johnsonSubgroup G k).Normal ∧ (johnsonSubgroup G (k + 1) ≤ johnsonSubgroup G k) ∧ (johnsonSubgroup G 0 = ⊤) ∧ (∀ φ : G ≃* G, φ ∈ johnsonSubgroup G 1 → ∀ g : G, Abelianization.of (φ g) = Abelianization.of g) := by sorry

end OMA.S_mo_264933
