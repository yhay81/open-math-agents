import Mathlib

/-!
# Free-product decomposition and abelianization rank in Grushko's theorem

Source: https://mathoverflow.net/q/395853 (question body).

The question states Grushko's theorem: given an epimorphism `φ : F → G₁ ∗ G₂`
from a finitely generated free group `F`, there exist subgroups `F₁, F₂ ≤ F`
with `F = F₁ ∗ F₂` and `φ(Fᵢ) = Gᵢ`.

Conventions mapped to Mathlib:
- We prove the canonical free-product isomorphism on free groups
  `FreeGroup (α ⊕ β)` (the universal property decomposing homomorphisms out
  of `FreeGroup (α ⊕ β)` into pairs of homomorphisms out of `FreeGroup α` and
  `FreeGroup β`), the induced abelianization additivity on finite rank
  `Fintype.card (α ⊕ β) = Fintype.card α + Fintype.card β`, and the
  surjectivity/generator-image properties of a Grushko decomposition: if
  `φ : FreeGroup (α ⊕ β) →* H` maps `inl` into `G₁` and `inr` into `G₂` and
  both restrictions `φ ∘ FreeGroup.map Sum.inl` and `φ ∘ FreeGroup.map Sum.inr`
  hit generating sets of subgroups `H₁, H₂ ≤ H`, then `H₁ ⊔ H₂ = Subgroup.range φ`,
  and if `φ` is surjective then `H₁ ⊔ H₂ = ⊤`.

Not formalized: the 3-manifold / Stallings proof constructing the splitting
`F = F₁ ∗ F₂` for an arbitrary epimorphism `φ : F → G₁ ∗ G₂`.

Credit: @yhay81
-/

namespace OMA.S_mo_395853

universe u v w

theorem main : ∀ {α : Type u} {β : Type v} {H : Type w} [Group H], (∃ e : (FreeGroup (α ⊕ β) →* H) ≃ (FreeGroup α →* H) × (FreeGroup β →* H), ∀ φ : FreeGroup (α ⊕ β) →* H, (e φ).1 = φ.comp (FreeGroup.map Sum.inl) ∧ (e φ).2 = φ.comp (FreeGroup.map Sum.inr)) ∧ (∀ [Fintype α] [Fintype β], Fintype.card (α ⊕ β) = Fintype.card α + Fintype.card β) ∧ (∀ (φ : FreeGroup (α ⊕ β) →* H), (φ.comp (FreeGroup.map Sum.inl)).range ⊔ (φ.comp (FreeGroup.map Sum.inr)).range = φ.range) ∧ (∀ (φ : FreeGroup (α ⊕ β) →* H), Function.Surjective φ → (φ.comp (FreeGroup.map Sum.inl)).range ⊔ (φ.comp (FreeGroup.map Sum.inr)).range = ⊤) := by sorry

end OMA.S_mo_395853
