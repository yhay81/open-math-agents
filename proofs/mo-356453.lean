import OMAStatements.S_mo_356453
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_356453.main := by
  intro C _ A B f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    exact ⟨fun g₁ g₂ _ ↦ hT.hom_ext g₁ g₂, fun h ↦ ⟨hT.from B, hT.hom_ext _ _⟩⟩
  · intro X Y c hc hX hY
    constructor
    · intro g₁ g₂ hfg
      dsimp only at hfg ⊢
      apply BinaryFan.IsLimit.hom_ext hc
      · apply hX.1; exact Eq.trans (Category.assoc f g₁ c.fst).symm (Eq.trans (congrArg (· ≫ c.fst) hfg) (Category.assoc f g₂ c.fst))
      · apply hY.1; exact Eq.trans (Category.assoc f g₁ c.snd).symm (Eq.trans (congrArg (· ≫ c.snd) hfg) (Category.assoc f g₂ c.snd))
    · intro h
      dsimp only
      rcases hX.2 (h ≫ c.fst) with ⟨g₁, hg₁⟩
      rcases hY.2 (h ≫ c.snd) with ⟨g₂, hg₂⟩
      refine ⟨BinaryFan.IsLimit.lift hc g₁ g₂, ?_⟩
      apply BinaryFan.IsLimit.hom_ext hc
      · rw [Category.assoc, BinaryFan.IsLimit.lift_fst]; exact hg₁
      · rw [Category.assoc, BinaryFan.IsLimit.lift_snd]; exact hg₂
  · intro X Y u v c hc hX hY
    constructor
    · intro g₁ g₂ hfg
      dsimp only at hfg ⊢
      apply Fork.IsLimit.hom_ext hc
      apply hX.1
      exact Eq.trans (Category.assoc f g₁ c.ι).symm (Eq.trans (congrArg (· ≫ c.ι) hfg) (Category.assoc f g₂ c.ι))
    · intro h
      dsimp only
      rcases hX.2 (h ≫ c.ι) with ⟨g, hg⟩
      have hcond : g ≫ u = g ≫ v := by
        apply hY.1
        dsimp only at hg ⊢
        rw [← Category.assoc, ← Category.assoc, hg, Category.assoc, c.condition, ← Category.assoc]
      refine ⟨Fork.IsLimit.lift hc g hcond, ?_⟩
      apply Fork.IsLimit.hom_ext hc
      rw [Category.assoc, Fork.IsLimit.lift_ι']
      exact hg
  · intro X Y s r hsr hY
    constructor
    · intro g₁ g₂ hfg
      dsimp only at hfg ⊢
      have h1 : g₁ ≫ s = g₂ ≫ s := hY.1 (Eq.trans (Category.assoc f g₁ s).symm (Eq.trans (congrArg (· ≫ s) hfg) (Category.assoc f g₂ s)))
      calc g₁ = g₁ ≫ 𝟙 X := (Category.comp_id g₁).symm
        _ = g₁ ≫ (s ≫ r) := by rw [hsr]
        _ = (g₁ ≫ s) ≫ r := (Category.assoc g₁ s r).symm
        _ = (g₂ ≫ s) ≫ r := by rw [h1]
        _ = g₂ ≫ (s ≫ r) := Category.assoc g₂ s r
        _ = g₂ ≫ 𝟙 X := by rw [hsr]
        _ = g₂ := Category.comp_id g₂
    · intro h
      dsimp only
      rcases hY.2 (h ≫ s) with ⟨g, hg⟩
      dsimp only at hg
      refine ⟨g ≫ r, ?_⟩
      rw [← Category.assoc, hg, Category.assoc, hsr, Category.comp_id]
  · intro X Y e hY
    constructor
    · intro g₁ g₂ hfg
      dsimp only at hfg ⊢
      have h1 : g₁ ≫ e.hom = g₂ ≫ e.hom := hY.1 (Eq.trans (Category.assoc f g₁ e.hom).symm (Eq.trans (congrArg (· ≫ e.hom) hfg) (Category.assoc f g₂ e.hom)))
      exact (cancel_mono e.hom).mp h1
    · intro h
      dsimp only
      rcases hY.2 (h ≫ e.hom) with ⟨g, hg⟩
      dsimp only at hg
      refine ⟨g ≫ e.inv, ?_⟩
      rw [← Category.assoc, hg, Category.assoc, e.hom_inv_id, Category.comp_id]
