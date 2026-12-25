import Mathlib

/-!
# First Group Cohomology `H¹(G, A) = Z¹(G, A) / B¹(G, A)` Foundation

Source: https://mathoverflow.net/questions/308377 (question body on
representability of `R¹ f_{*,fppf} 𝒜` for a finite flat morphism `f` and smooth
commutative group scheme `𝒜`).

For any group `G`, additive commutative group `A`, and action `σ : G →* (A ≃+ A)`:
1. The crossed homomorphisms (1-cocycles)
   `Z¹ := {c : G → A | ∀ g h, c (g * h) = c g + σ g (c h)}` form an
   `AddSubgroup (G → A)`.
2. The 1-coboundaries `B¹ := {c : G → A | ∃ a : A, ∀ g, c g = σ g a - a}` form
   an `AddSubgroup (G → A)` satisfying `B¹ ≤ Z¹`.
3. Trivial action collapse: if `∀ g a, σ g a = a`, then `B¹ = ⊥` and
   `Z¹` coincides with additive/group homomorphisms `G →* Multiplicative A`.

What is not formalized: fppf sheaf cohomology `R¹ f_{*,fppf} 𝒜` or its
representability as a smooth group scheme or algebraic space.

Credit: @yhay81
-/

namespace OMA.S_mo_308377

theorem main : ∀ (G A : Type) [Group G] [AddCommGroup A] (σ : G → (A →+ A)), (∀ a : A, σ 1 a = a) → (∀ g h : G, ∀ a : A, σ (g * h) a = σ g (σ h a)) → (∃ Z B : AddSubgroup (G → A), (∀ c, c ∈ Z ↔ ∀ g h : G, c (g * h) = c g + σ g (c h)) ∧ (∀ c, c ∈ B ↔ ∃ a : A, ∀ g : G, c g = σ g a - a) ∧ B ≤ Z ∧ ((∀ g a, σ g a = a) → B = ⊥ ∧ ∀ c, c ∈ Z ↔ ∀ g h : G, c (g * h) = c g + c h)) := by sorry

end OMA.S_mo_308377
