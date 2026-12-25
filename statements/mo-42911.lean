import Mathlib

/-!
# Cohesive Adjoint Quadruples `Π ⊣ Disc ⊣ Γ ⊣ Codisc` (MO 42911)

Source: https://mathoverflow.net/q/42911
Claims live in Question body:
- Question recalls the definition of a cohesive (∞-)topos: a geometric morphism `Γ : ℋ → 𝒮`
  fitting into an adjoint quadruple `Π ⊣ Disc ⊣ Γ ⊣ Codisc` with `Disc` and `Codisc` fully
  faithful and `Π` preserving finite products.

Conventions mapped to Mathlib:
- Given categories `𝒞 : Type u₁`, `𝒟 : Type u₂` (`[Category.{v} 𝒞]`, `[Category.{v} 𝒟]`) and four
  functors `Π Γ : 𝒞 ⥤ 𝒟`, `Disc Codisc : 𝒟 ⥤ 𝒞` with adjunctions `Π ⊣ Disc`, `Disc ⊣ Γ`,
  `Γ ⊣ Codisc` and `[Disc.Full] [Disc.Faithful] [Codisc.Full] [Codisc.Faithful]`:
  1. **Limit and colimit preservation**: `Π`, `Disc`, and `Γ` preserve all colimits
     (`Limits.PreservesColimitsOfSize.{v, v}`), while `Disc`, `Γ`, and `Codisc` preserve all
     limits (`Limits.PreservesLimitsOfSize.{v, v}`).
  2. **Unit and counit isomorphisms from full faithfulness**: `adj₁.counit` (`Disc ⋙ Π ⟶ 𝟭 𝒟`),
     `adj₂.unit` (`𝟭 𝒟 ⟶ Disc ⋙ Γ`), and `adj₃.counit` (`Codisc ⋙ Γ ⟶ 𝟭 𝒟`) are all natural
     isomorphisms, yielding natural isomorphisms `Disc ⋙ Π ≅ 𝟭 𝒟`, `Disc ⋙ Γ ≅ 𝟭 𝒟`, and
     `Codisc ⋙ Γ ≅ 𝟭 𝒟`.
- **Concrete topological realization (1-categorical archetype)**: for topological spaces, the
  quadruple `ConnectedComponents ⊣ discrete ⊣ forget ⊣ indiscrete` satisfies the exact universal
  properties:
  1. `(ConnectedComponents Y → X) ≃ {f : Y → X // @Continuous Y X _ ⊥ f}` for locally connected `Y` (`Π₀ ⊣ Disc`).
  2. `{f : X → Y // @Continuous X Y ⊥ _ f} ≃ (X → Y)` (`Disc ⊣ Γ`).
  3. `{f : Y → X // @Continuous Y X _ ⊤ f} ≃ (Y → X)` (`Γ ⊣ Codisc`).
  4. `ConnectedComponents X ≃ X` when `X` carries the discrete topology `⊥` (`Π₀ ∘ Disc ≃ id`).

What is not stated: cohesive `∞`-toposes over `∞`-sites, derived cohesive `∞`-toposes, or the
`∞`-quasitopos structure on concrete objects.

Credit: @yhay81
-/

universe u₁ u₂ v

namespace OMA.S_mo_42911

open CategoryTheory Limits

/-- For a cohesive adjoint quadruple `Π ⊣ Disc ⊣ Γ ⊣ Codisc` with `Disc` and `Codisc` fully
faithful, `Π, Disc, Γ` preserve colimits, `Disc, Γ, Codisc` preserve limits, and
`Disc ⋙ Π ≅ 𝟭 𝒟`, `Disc ⋙ Γ ≅ 𝟭 𝒟`, `Codisc ⋙ Γ ≅ 𝟭 𝒟`; plus the concrete topological
universal properties of `ConnectedComponents ⊣ discrete ⊣ forget ⊣ indiscrete`. -/
theorem main : (∀ (𝒞 : Type u₁) [Category.{v} 𝒞] (𝒟 : Type u₂) [Category.{v} 𝒟] (Pi Γ : 𝒞 ⥤ 𝒟) (Disc Codisc : 𝒟 ⥤ 𝒞) (adj₁ : Pi ⊣ Disc) (adj₂ : Disc ⊣ Γ) (adj₃ : Γ ⊣ Codisc) [Disc.Full] [Disc.Faithful] [Codisc.Full] [Codisc.Faithful], PreservesColimitsOfSize.{v, v} Pi ∧ PreservesColimitsOfSize.{v, v} Disc ∧ PreservesColimitsOfSize.{v, v} Γ ∧ PreservesLimitsOfSize.{v, v} Disc ∧ PreservesLimitsOfSize.{v, v} Γ ∧ PreservesLimitsOfSize.{v, v} Codisc ∧ IsIso adj₁.counit ∧ IsIso adj₂.unit ∧ IsIso adj₃.counit ∧ Nonempty (Disc ⋙ Pi ≅ 𝟭 𝒟) ∧ Nonempty (Disc ⋙ Γ ≅ 𝟭 𝒟) ∧ Nonempty (Codisc ⋙ Γ ≅ 𝟭 𝒟)) ∧ (∀ (X Y : Type u₁) [TopologicalSpace Y] [LocallyConnectedSpace Y], Nonempty ((ConnectedComponents Y → X) ≃ {f : Y → X // @Continuous Y X _ ⊥ f}) ∧ Nonempty ({f : X → Y // @Continuous X Y ⊥ _ f} ≃ (X → Y)) ∧ Nonempty ({f : Y → X // @Continuous Y X _ ⊤ f} ≃ (Y → X)) ∧ Nonempty (@ConnectedComponents X ⊥ ≃ X)) := by sorry

end OMA.S_mo_42911
