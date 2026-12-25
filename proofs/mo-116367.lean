import OMAStatements.S_mo_116367
import Mathlib

namespace MO116367

open CategoryTheory Opposite

private lemma sieve_eq_top_or_bot {C : Type 1} [Groupoid.{1} C] {X : C} (S : Sieve X) :
    S = ⊤ ∨ S = ⊥ := by
  by_cases h : ∃ (Y : C) (f : Y ⟶ X), S.arrows f
  · left
    obtain ⟨Y, f, hf⟩ := h
    ext Z g
    simp only [Sieve.top_apply, iff_true]
    have hg : g = (g ≫ inv f) ≫ f := by simp
    rw [hg]
    exact S.downward_closed hf (g ≫ inv f)
  · right
    push Not at h
    ext Z g
    simp [h Z g]

private lemma pullback_bot {C : Type 1} [Groupoid.{1} C] {X Y : C} (f : X ⟶ Y) :
    Sieve.pullback f (⊥ : Sieve Y) = ⊥ := by
  ext Z g
  simp

private lemma main_proof : ∀ (C : Type 1) [Groupoid.{1} C],
    (∀ (J : GrothendieckTopology C) (X : C) (S : Sieve X), S ∈ J X ↔ S = ⊤ ∨ (S = ⊥ ∧ ⊥ ∈ J X)) ∧
    ((∀ (J : GrothendieckTopology C) (X Y : C), Nonempty (X ⟶ Y) → ⊥ ∈ J X → ⊥ ∈ J Y) ∧
      ∀ Z : Set C, (∀ X Y : C, Nonempty (X ⟶ Y) → X ∈ Z → Y ∈ Z) →
        ∃! J : GrothendieckTopology C, ∀ X : C, ⊥ ∈ J X ↔ X ∈ Z) ∧
    (∀ (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type 1),
      Presieve.IsSheaf J P ↔ ∀ X : C, ⊥ ∈ J X → ∃! _s : P.obj (Opposite.op X), True) ∧
    (∀ J : GrothendieckTopology C, (∀ X : C, ⊥ ∉ J X) →
      (∀ (X : C) (S : Sieve X), S ∈ J X → S = ⊤) ∧ ∀ P : Cᵒᵖ ⥤ Type 1, Presieve.IsSheaf J P) := by
  intro C _
  have h1 : ∀ (J : GrothendieckTopology C) (X : C) (S : Sieve X),
      S ∈ J X ↔ S = ⊤ ∨ (S = ⊥ ∧ ⊥ ∈ J X) := by
    intro J X S
    constructor
    · intro hS
      rcases sieve_eq_top_or_bot S with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, hS⟩
    · rintro (rfl | ⟨rfl, hbot⟩)
      · exact J.top_mem X
      · exact hbot
  have h2a : ∀ (J : GrothendieckTopology C) (X Y : C), Nonempty (X ⟶ Y) → ⊥ ∈ J X → ⊥ ∈ J Y := by
    intro J X Y ⟨f⟩ hX
    have hp := J.pullback_stable (inv f) hX
    rwa [pullback_bot] at hp
  have h2b : ∀ Z : Set C, (∀ X Y : C, Nonempty (X ⟶ Y) → X ∈ Z → Y ∈ Z) →
      ∃! J : GrothendieckTopology C, ∀ X : C, ⊥ ∈ J X ↔ X ∈ Z := by
    intro Z hZ
    let J : GrothendieckTopology C :=
      { sieves := fun X => {S | S = ⊤ ∨ (S = ⊥ ∧ X ∈ Z)}
        top_mem' := fun X => Or.inl rfl
        pullback_stable' := by
          intro X Y S f hS
          rcases hS with rfl | ⟨rfl, hXZ⟩
          · left; simp
          · right; exact ⟨pullback_bot f, hZ X Y ⟨inv f⟩ hXZ⟩
        transitive' := by
          intro X S hS R hR
          rcases hS with rfl | ⟨rfl, hXZ⟩
          · have h1' := hR (f := 𝟙 X) (by simp)
            simpa using h1'
          · rcases sieve_eq_top_or_bot R with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨rfl, hXZ⟩ }
    refine ⟨J, fun X => ?_, fun J' hJ' => ?_⟩
    · change ((⊥ : Sieve X) = ⊤ ∨ ((⊥ : Sieve X) = ⊥ ∧ X ∈ Z)) ↔ X ∈ Z
      constructor
      · rintro (heq | ⟨_, hXZ⟩)
        · exfalso
          have := congrArg (fun S : Sieve X => S.arrows (𝟙 X)) heq
          simp at this
        · exact hXZ
      · intro hXZ; exact Or.inr ⟨rfl, hXZ⟩
    · ext X S
      rw [h1 J' X S, hJ' X]
      rfl
  have h3 : ∀ (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type 1),
      Presieve.IsSheaf J P ↔ ∀ X : C, ⊥ ∈ J X → ∃! _s : P.obj (Opposite.op X), True := by
    intro J P
    constructor
    · intro hsh X hbot
      have hsf := hsh (⊥ : Sieve X) hbot
      obtain ⟨s, _, huniq⟩ := hsf (fun _ _ hg => False.elim hg) (fun _ _ _ _ _ _ _ _ hg => False.elim hg)
      exact ⟨s, trivial, fun s' _ => huniq s' (fun _ _ hg => False.elim hg)⟩
    · intro hall X S hS
      rcases (h1 J X S).mp hS with rfl | ⟨rfl, hbot⟩
      · intro x hx
        refine ⟨x (𝟙 X) (by simp), ?_, ?_⟩
        · intro Y f _
          have hc := hx (f₁ := 𝟙 X) (f₂ := f) (g₁ := f) (g₂ := 𝟙 Y) (by simp) (by simp) (by simp)
          simpa using hc
        · intro s hs
          have := hs (𝟙 X) (by simp)
          simpa using this
      · obtain ⟨s, _, huniq⟩ := hall X hbot
        intro _ _
        exact ⟨s, fun _ _ hg => False.elim hg, fun s' _ => huniq s' trivial⟩
  have h4 : ∀ J : GrothendieckTopology C, (∀ X : C, ⊥ ∉ J X) →
      (∀ (X : C) (S : Sieve X), S ∈ J X → S = ⊤) ∧ ∀ P : Cᵒᵖ ⥤ Type 1, Presieve.IsSheaf J P := by
    intro J hno
    constructor
    · intro X S hS
      rcases (h1 J X S).mp hS with rfl | ⟨rfl, hbot⟩
      · rfl
      · exact absurd hbot (hno X)
    · intro P
      rw [h3 J P]
      intro X hbot
      exact absurd hbot (hno X)
  exact ⟨h1, ⟨h2a, h2b⟩, h3, h4⟩

end MO116367

theorem OMA.solution : type_of% @OMA.S_mo_116367.main := MO116367.main_proof
