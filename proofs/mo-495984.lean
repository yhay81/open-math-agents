import OMAStatements.S_mo_495984

open OMA.S_mo_495984

private lemma wadgeLE_refl (A : Set (ℕ → ℕ)) : wadgeLE A A :=
  ⟨id, continuous_id, rfl⟩

private lemma wadgeLE_trans {A B C : Set (ℕ → ℕ)} (h1 : wadgeLE A B) (h2 : wadgeLE B C) :
    wadgeLE A C := by
  rcases h1 with ⟨f, hf, rfl⟩
  rcases h2 with ⟨g, hg, rfl⟩
  exact ⟨g ∘ f, hg.comp hf, rfl⟩

private lemma wadgeLE_compl {A B : Set (ℕ → ℕ)} (h : wadgeLE A B) : wadgeLE Aᶜ Bᶜ := by
  rcases h with ⟨f, hf, rfl⟩
  exact ⟨f, hf, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_495984.main := by
  constructor
  · intro A B
    exact ⟨wadgeLE_compl, fun h => by simpa [compl_compl] using wadgeLE_compl h⟩
  · let le : Quot wadgeEquiv → Quot wadgeEquiv → Prop :=
      Quot.lift₂ wadgeLE
        (fun A B₁ B₂ h => propext ⟨fun h1 => wadgeLE_trans h1 h.1, fun h2 => wadgeLE_trans h2 h.2⟩)
        (fun A₁ A₂ B h => propext ⟨fun h1 => wadgeLE_trans h.2 h1, fun h2 => wadgeLE_trans h.1 h2⟩)
    refine ⟨le, fun A B => Iff.rfl, ?_, ?_, ?_⟩
    · intro x
      induction x using Quot.ind with
      | _ A => exact wadgeLE_refl A
    · intro x y z
      induction x using Quot.ind with
      | _ A =>
        induction y using Quot.ind with
        | _ B =>
          induction z using Quot.ind with
          | _ C => exact wadgeLE_trans
    · intro x y
      induction x using Quot.ind with
      | _ A =>
        induction y using Quot.ind with
        | _ B =>
          intro h1 h2
          exact Quot.sound ⟨h1, h2⟩
