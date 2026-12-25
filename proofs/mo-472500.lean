import OMAStatements.S_mo_472500
import Mathlib

open CategoryTheory OMA.S_mo_472500

private theorem retract_comp {E : Type*} [Category* E] {A B C D : E} {f : A ⟶ B} {g : C ⟶ D}
    (hr : IsRetract f g) : ∃ (i₁ : A ⟶ C) (r₁ : C ⟶ A) (i₂ : B ⟶ D) (r₂ : D ⟶ B),
      i₁ ≫ r₁ = 𝟙 A ∧ i₂ ≫ r₂ = 𝟙 B ∧ i₁ ≫ g = f ≫ i₂ ∧ r₁ ≫ f = g ≫ r₂ := hr

theorem OMA.solution : type_of% @OMA.S_mo_472500.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ M _ W F hW23 hWiso hWret hFiso hFcomp hFret
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X Y Z f g
      exact ⟨fun hf hg x => (hW23 (f.app x) (g.app x)).1 (hf x) (hg x),
             fun hf hfg x => (hW23 (f.app x) (g.app x)).2.1 (hf x) (hfg x),
             fun hg hfg x => (hW23 (f.app x) (g.app x)).2.2 (hg x) (hfg x)⟩
    · intro G H η _ x; exact hWiso (η.app x) inferInstance
    · intro A B C D f g ⟨i₁, r₁, i₂, r₂, h1, h2, h3, h4⟩ hg x
      exact hWret (f.app x) (g.app x)
        ⟨i₁.app x, r₁.app x, i₂.app x, r₂.app x,
          congrArg (fun θ => θ.app x) h1,
          congrArg (fun θ => θ.app x) h2,
          congrArg (fun θ => θ.app x) h3,
          congrArg (fun θ => θ.app x) h4⟩ (hg x)
    · intro G H η _ x; exact hFiso (η.app x) inferInstance
    · intro G H K η θ hη hθ x; exact hFcomp (η.app x) (θ.app x) (hη x) (hθ x)
    · intro A B C D f g ⟨i₁, r₁, i₂, r₂, h1, h2, h3, h4⟩ hg x
      exact hFret (f.app x) (g.app x)
        ⟨i₁.app x, r₁.app x, i₂.app x, r₂.app x,
          congrArg (fun θ => θ.app x) h1,
          congrArg (fun θ => θ.app x) h2,
          congrArg (fun θ => θ.app x) h3,
          congrArg (fun θ => θ.app x) h4⟩ (hg x)
    · intro A B X Y i p hi hp hw
      exact hi p ⟨hp, hw⟩
  · intro E _ R
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A B i _ X Y p _ u v _
      exact ⟨inv i ≫ u, IsIso.hom_inv_id_assoc i u, by
        rw [Category.assoc]; rw [show u ≫ p = i ≫ v from by assumption]
        exact IsIso.inv_hom_id_assoc i v⟩
    · intro A B C i j hi hj X Y p hp u v hsq
      obtain ⟨l₁, hl₁u, hl₁p⟩ := hi p hp u (j ≫ v) (by rw [← Category.assoc, hsq])
      obtain ⟨l₂, hl₂l, hl₂p⟩ := hj p hp l₁ v hl₁p
      exact ⟨l₂, by rw [Category.assoc, hl₂l, hl₁u], hl₂p⟩
    · intro A B C D f g ⟨i₁, r₁, i₂, r₂, h1, h2, h3, h4⟩ hg X Y p hp u v hsq
      have hsq' : (r₁ ≫ u) ≫ p = g ≫ (r₂ ≫ v) := by
        rw [Category.assoc, hsq, ← Category.assoc, h4, Category.assoc]
      obtain ⟨l, hl1, hl2⟩ := hg p hp (r₁ ≫ u) (r₂ ≫ v) hsq'
      refine ⟨i₂ ≫ l, ?_, ?_⟩
      · rw [← Category.assoc, ← h3, Category.assoc, hl1, ← Category.assoc, h1, Category.id_comp]
      · rw [Category.assoc, hl2, ← Category.assoc, h2, Category.id_comp]
    · intro A B C D i f g j hpo hi X Y p hp u v hsq
      have hsq' : (f ≫ u) ≫ p = i ≫ (g ≫ v) := by
        rw [Category.assoc, hsq, ← Category.assoc, ← hpo.w, Category.assoc]
      obtain ⟨l, hl1, hl2⟩ := hi p hp (f ≫ u) (g ≫ v) hsq'
      refine ⟨hpo.desc l u hl1, ?_, ?_⟩
      · exact hpo.inr_desc l u hl1
      · exact hpo.hom_ext (by rw [← Category.assoc, hpo.inl_desc, hl2])
          (by rw [← Category.assoc, hpo.inr_desc, hsq])
  · intro C _
    refine ⟨inferInstance, inferInstance, ?_⟩
    intro J _ K c hc
    exact ⟨Limits.isLimitOfPreserves (yoneda (C := C)) hc⟩
  · intro E _ S
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A B f hf Z hZ; exact hZ f hf
    · intro A B f _ Z _
      exact ⟨fun h₁ h₂ heq => by
        have := congrArg (inv f ≫ ·) heq
        simpa [Category.assoc] using this,
        fun g => ⟨inv f ≫ g, by simp⟩⟩
    · intro X Y Z f g
      have hcomp : ∀ W : E, (fun h : Z ⟶ W => (f ≫ g) ≫ h) = (fun h => f ≫ h) ∘ (fun h => g ≫ h) := by
        intro W; funext h; exact Category.assoc f g h
      refine ⟨fun hf hg W hW => ?_, fun hf hfg W hW => ?_, fun hg hfg W hW => ?_⟩
      · rw [hcomp]; exact (hf W hW).comp (hg W hW)
      · have h := hfg W hW; rw [hcomp] at h
        exact (hf W hW).of_comp_iff' _ |>.mp h
      · have h := hfg W hW; rw [hcomp] at h
        exact (hg W hW).of_comp_iff _ |>.mp h
    · intro A B C D f g ⟨i₁, r₁, i₂, r₂, h1, h2, h3, h4⟩ hg Z hZ
      obtain ⟨hinj, hsurj⟩ := hg Z hZ
      constructor
      · intro u₁ u₂ heq
        dsimp only at heq
        have hcomp : g ≫ (r₂ ≫ u₁) = g ≫ (r₂ ≫ u₂) := by
          rw [← Category.assoc, ← h4, Category.assoc, heq, ← Category.assoc, h4, Category.assoc]
        have hr := hinj hcomp
        have := congrArg (i₂ ≫ ·) hr
        simpa only [← Category.assoc, h2, Category.id_comp] using this
      · intro v
        obtain ⟨w, hw⟩ := hsurj (r₁ ≫ v)
        dsimp only at hw ⊢
        refine ⟨i₂ ≫ w, ?_⟩
        rw [← Category.assoc, ← h3, Category.assoc, hw, ← Category.assoc, h1, Category.id_comp]
