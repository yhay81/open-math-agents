import OMAStatements.S_mo_42911
import Mathlib

namespace OMA.P_mo_42911

open CategoryTheory Limits

private lemma part_quad (𝒞 : Type u₁) [Category.{v} 𝒞] (𝒟 : Type u₂) [Category.{v} 𝒟]
    (Pi Γ : 𝒞 ⥤ 𝒟) (Disc Codisc : 𝒟 ⥤ 𝒞)
    (adj₁ : Pi ⊣ Disc) (adj₂ : Disc ⊣ Γ) (adj₃ : Γ ⊣ Codisc)
    [Disc.Full] [Disc.Faithful] [Codisc.Full] [Codisc.Faithful] :
    PreservesColimitsOfSize.{v, v} Pi ∧ PreservesColimitsOfSize.{v, v} Disc ∧
    PreservesColimitsOfSize.{v, v} Γ ∧ PreservesLimitsOfSize.{v, v} Disc ∧
    PreservesLimitsOfSize.{v, v} Γ ∧ PreservesLimitsOfSize.{v, v} Codisc ∧
    IsIso adj₁.counit ∧ IsIso adj₂.unit ∧ IsIso adj₃.counit ∧
    Nonempty (Disc ⋙ Pi ≅ 𝟭 𝒟) ∧ Nonempty (Disc ⋙ Γ ≅ 𝟭 𝒟) ∧
    Nonempty (Codisc ⋙ Γ ≅ 𝟭 𝒟) := by
  have h1 : IsIso adj₁.counit := inferInstance
  have h2 : IsIso adj₂.unit := inferInstance
  have h3 : IsIso adj₃.counit := inferInstance
  exact ⟨adj₁.leftAdjoint_preservesColimits, adj₂.leftAdjoint_preservesColimits,
    adj₃.leftAdjoint_preservesColimits, adj₁.rightAdjoint_preservesLimits,
    adj₂.rightAdjoint_preservesLimits, adj₃.rightAdjoint_preservesLimits,
    h1, h2, h3, ⟨asIso adj₁.counit⟩, ⟨(asIso adj₂.unit).symm⟩, ⟨asIso adj₃.counit⟩⟩

private lemma part_top (X Y : Type u₁) [TopologicalSpace Y] [LocallyConnectedSpace Y] :
    Nonempty ((ConnectedComponents Y → X) ≃ {f : Y → X // @Continuous Y X _ ⊥ f}) ∧
    Nonempty ({f : X → Y // @Continuous X Y ⊥ _ f} ≃ (X → Y)) ∧
    Nonempty ({f : Y → X // @Continuous Y X _ ⊤ f} ≃ (Y → X)) ∧
    Nonempty (@ConnectedComponents X ⊥ ≃ X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨{
      toFun := fun g => ⟨fun y => g (_root_.ConnectedComponents.mk y), by
        let : TopologicalSpace X := ⊥
        have : DiscreteTopology X := ⟨rfl⟩
        rw [continuous_discrete_rng]
        intro x
        have hcomp : ∀ y₁ y₂ : Y, y₂ ∈ connectedComponent y₁ → g (_root_.ConnectedComponents.mk y₁) =
            g (_root_.ConnectedComponents.mk y₂) := fun y₁ y₂ hy =>
          congrArg g ((_root_.ConnectedComponents.coe_eq_coe' (x := y₂) (y := y₁)).mpr hy).symm
        refine isOpen_iff_forall_mem_open.mpr fun y hy => ?_
        have hsub : connectedComponent y ⊆ (fun y => g (_root_.ConnectedComponents.mk y)) ⁻¹' {x} := by
          intro y' hy'
          change g (_root_.ConnectedComponents.mk y') = x
          rw [← hcomp y y' hy']
          exact hy
        exact ⟨connectedComponent y, hsub, isOpen_connectedComponent, mem_connectedComponent⟩⟩
      invFun := fun ⟨f, hf⟩ =>
        letI : TopologicalSpace X := ⊥
        haveI : DiscreteTopology X := ⟨rfl⟩
        Quotient.lift f (fun y₁ y₂ hy => by
          have hy' : y₂ ∈ connectedComponent y₁ := by
            have hcc : connectedComponent y₁ = connectedComponent y₂ := hy
            exact hcc ▸ mem_connectedComponent
          have hc : IsPreconnected (f '' connectedComponent y₁) :=
            isPreconnected_connectedComponent.image f hf.continuousOn
          have hsub : (f '' connectedComponent y₁).Subsingleton := by
            intro a ha b hb
            by_contra hne
            obtain ⟨z, _, hz1, hz2⟩ := hc {a} {a}ᶜ (isOpen_discrete _) (isOpen_discrete _)
              (fun w _ => by by_cases hw : w = a <;> simp [hw])
              ⟨a, ha, rfl⟩ ⟨b, hb, Ne.symm hne⟩
            exact hz2 hz1
          exact hsub ⟨y₁, mem_connectedComponent, rfl⟩ ⟨y₂, hy', rfl⟩)
      left_inv := fun g => funext fun c => by
        obtain ⟨y, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
        rfl
      right_inv := fun ⟨f, _⟩ => Subtype.ext (funext fun y => rfl) }⟩
  · refine ⟨{
      toFun := fun f => f.1
      invFun := fun f => ⟨f, by
        let : TopologicalSpace X := ⊥
        have : DiscreteTopology X := ⟨rfl⟩
        exact continuous_of_discreteTopology⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }⟩
  · refine ⟨{
      toFun := fun f => f.1
      invFun := fun f => ⟨f, by
        let : TopologicalSpace X := ⊤
        exact continuous_top⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }⟩
  · let : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    refine ⟨{
      toFun := Quotient.lift id (fun x₁ x₂ hx => by
        have hx' : x₂ ∈ connectedComponent x₁ := by
          have hcc : connectedComponent x₁ = connectedComponent x₂ := hx
          exact hcc ▸ mem_connectedComponent
        have hsub : (connectedComponent x₁).Subsingleton := by
          intro a ha b hb
          by_contra hne
          obtain ⟨z, _, hz1, hz2⟩ := isPreconnected_connectedComponent {a} {a}ᶜ
            (isOpen_discrete _) (isOpen_discrete _)
            (fun w _ => by by_cases hw : w = a <;> simp [hw])
            ⟨a, ha, rfl⟩ ⟨b, hb, Ne.symm hne⟩
          exact hz2 hz1
        exact hsub mem_connectedComponent hx')
      invFun := _root_.ConnectedComponents.mk
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
        rfl
      right_inv := fun x => rfl }⟩

end OMA.P_mo_42911

theorem OMA.solution : type_of% @OMA.S_mo_42911.main :=
  ⟨OMA.P_mo_42911.part_quad, OMA.P_mo_42911.part_top⟩
