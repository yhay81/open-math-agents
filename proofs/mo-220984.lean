import OMAStatements.S_mo_220984
import Mathlib

open CategoryTheory OMA.S_mo_220984

namespace OMA_Helpers

private lemma skeleton_iff_section (C : Type) [Category C] :
    (∃ S : Set C, IsSkeletonSet S) ↔
      ∃ s : Quotient (isoSetoid C) → C,
        ∀ q : Quotient (isoSetoid C), Quotient.mk (isoSetoid C) (s q) = q := by
  constructor
  · rintro ⟨S, huniq, hex⟩
    have hex_uniq : ∀ X : C, ∃! Y : C, Y ∈ S ∧ Nonempty (X ≅ Y) := by
      intro X
      obtain ⟨Y, hYS, hXY⟩ := hex X
      refine ⟨Y, ⟨hYS, hXY⟩, fun Z ⟨hZS, hXZ⟩ => ?_⟩
      obtain ⟨e₁⟩ := hXZ
      obtain ⟨e₂⟩ := hXY
      exact huniq Z hZS Y hYS ⟨e₁.symm.trans e₂⟩
    let pick : C → C := fun X => Classical.choose (hex_uniq X)
    have hpick_spec : ∀ X : C, pick X ∈ S ∧ Nonempty (X ≅ pick X) := fun X =>
      (Classical.choose_spec (hex_uniq X)).1
    have hpick_resp : ∀ X Y : C, (isoSetoid C).r X Y → pick X = pick Y := by
      intro X Y ⟨e⟩
      have hX := hpick_spec X
      have hY := hpick_spec Y
      obtain ⟨eX⟩ := hX.2
      obtain ⟨eY⟩ := hY.2
      exact huniq (pick X) hX.1 (pick Y) hY.1 ⟨eX.symm.trans (e.trans eY)⟩
    let s : Quotient (isoSetoid C) → C := Quotient.lift pick hpick_resp
    refine ⟨s, fun q => ?_⟩
    refine Quotient.inductionOn q fun X => ?_
    change Quotient.mk (isoSetoid C) (pick X) = Quotient.mk (isoSetoid C) X
    apply Quotient.sound
    obtain ⟨e⟩ := (hpick_spec X).2
    exact ⟨e.symm⟩
  · rintro ⟨s, hs⟩
    refine ⟨Set.range s, ?_, ?_⟩
    · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ h
      have hq : Quotient.mk (isoSetoid C) (s q₁) = Quotient.mk (isoSetoid C) (s q₂) :=
        Quotient.sound h
      rw [hs q₁, hs q₂] at hq
      rw [hq]
    · intro X
      refine ⟨s (Quotient.mk (isoSetoid C) X), ⟨Quotient.mk (isoSetoid C) X, rfl⟩, ?_⟩
      have hq : Quotient.mk (isoSetoid C) X =
          Quotient.mk (isoSetoid C) (s (Quotient.mk (isoSetoid C) X)) := (hs _).symm
      exact Quotient.exact hq

private lemma skeleton_bijection (C : Type) [Category C]
    (S₁ S₂ : Set C) (h₁ : IsSkeletonSet S₁) (h₂ : IsSkeletonSet S₂) :
    ∃ e : S₁ ≃ S₂, ∀ x : S₁, Nonempty ((x : C) ≅ (e x : C)) := by
  have hf_ex : ∀ x : S₁, ∃ y : S₂, Nonempty ((x : C) ≅ (y : C)) := fun x => by
    obtain ⟨y, hy, hxy⟩ := h₂.2 x.1
    exact ⟨⟨y, hy⟩, hxy⟩
  have hg_ex : ∀ y : S₂, ∃ x : S₁, Nonempty ((y : C) ≅ (x : C)) := fun y => by
    obtain ⟨x, hx, hyx⟩ := h₁.2 y.1
    exact ⟨⟨x, hx⟩, hyx⟩
  choose f hf using hf_ex
  choose g hg using hg_ex
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · intro x
    apply Subtype.ext
    obtain ⟨e₁⟩ := hf x
    obtain ⟨e₂⟩ := hg (f x)
    exact h₁.1 (g (f x)).1 (g (f x)).2 x.1 x.2 ⟨e₂.symm.trans e₁.symm⟩
  · intro y
    apply Subtype.ext
    obtain ⟨e₁⟩ := hg y
    obtain ⟨e₂⟩ := hf (g y)
    exact h₂.1 (f (g y)).1 (f (g y)).2 y.1 y.2 ⟨e₂.symm.trans e₁.symm⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_220984.main := fun C _ =>
  ⟨OMA_Helpers.skeleton_iff_section C, OMA_Helpers.skeleton_bijection C⟩
