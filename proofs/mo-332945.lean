import OMAStatements.S_mo_332945

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_332945.main := by
  intro C _ A L hQL hEpiL H hH n B q hQq hd1 hd2
  have hQiter : ∀ k : ℕ, OMA.S_mo_332945.Quot (OMA.S_mo_332945.iter L k) := by
    intro k
    induction k with
    | zero =>
      intro Z f _
      refine ⟨f, by simp [OMA.S_mo_332945.iter], fun g hg => by simpa [OMA.S_mo_332945.iter] using hg⟩
    | succ k ih =>
      intro Z f hf
      have hf_L : OMA.S_mo_332945.Descends L f := by
        intro T x y hxy
        apply hf T x y
        simp only [OMA.S_mo_332945.iter, ← Category.assoc, hxy]
      obtain ⟨g, hg, hg_uniq⟩ := hQL Z f hf_L
      have hg_iter : OMA.S_mo_332945.Descends (OMA.S_mo_332945.iter L k) g := by
        intro T x y hxy
        obtain ⟨U₁, p₁, hp₁, z₁, hz₁⟩ := hEpiL T x
        obtain ⟨U₂, p₂, hp₂, z₂, hz₂⟩ := hEpiL U₁ (p₁ ≫ y)
        have heq : (p₂ ≫ z₁) ≫ (L ≫ OMA.S_mo_332945.iter L k) = z₂ ≫ (L ≫ OMA.S_mo_332945.iter L k) := by
          calc (p₂ ≫ z₁) ≫ (L ≫ OMA.S_mo_332945.iter L k)
              = p₂ ≫ (z₁ ≫ L) ≫ OMA.S_mo_332945.iter L k := by simp [Category.assoc]
            _ = p₂ ≫ p₁ ≫ x ≫ OMA.S_mo_332945.iter L k := by rw [hz₁]; simp [Category.assoc]
            _ = p₂ ≫ p₁ ≫ y ≫ OMA.S_mo_332945.iter L k := by rw [hxy]
            _ = (p₂ ≫ p₁ ≫ y) ≫ OMA.S_mo_332945.iter L k := by simp [Category.assoc]
            _ = (z₂ ≫ L) ≫ OMA.S_mo_332945.iter L k := by rw [hz₂]
            _ = z₂ ≫ (L ≫ OMA.S_mo_332945.iter L k) := by simp [Category.assoc]
        have hf_eq := hf U₂ (p₂ ≫ z₁) z₂ heq
        rw [← hg] at hf_eq
        have hres : p₂ ≫ p₁ ≫ x ≫ g = p₂ ≫ p₁ ≫ y ≫ g := by
          calc p₂ ≫ p₁ ≫ x ≫ g
              = p₂ ≫ (z₁ ≫ L) ≫ g := by rw [hz₁]; simp [Category.assoc]
            _ = (p₂ ≫ z₁) ≫ (L ≫ g) := by simp [Category.assoc]
            _ = z₂ ≫ (L ≫ g) := hf_eq
            _ = (z₂ ≫ L) ≫ g := by simp [Category.assoc]
            _ = p₂ ≫ p₁ ≫ y ≫ g := by rw [hz₂]; simp [Category.assoc]
        have h1 := (cancel_epi p₂).mp hres
        exact (cancel_epi p₁).mp h1
      obtain ⟨h, hh, hh_uniq⟩ := ih Z g hg_iter
      refine ⟨h, ?_, ?_⟩
      · simp only [OMA.S_mo_332945.iter, Category.assoc, hh, hg]
      · intro h' hh'
        apply hh_uniq
        apply hg_uniq
        simpa [OMA.S_mo_332945.iter, Category.assoc] using hh'
  obtain ⟨hom, hhom, _⟩ := hQq A (OMA.S_mo_332945.iter L n) hd1
  obtain ⟨inv, hinv, _⟩ := hQiter n B q hd2
  have h1 : inv ≫ hom = 𝟙 A :=
    (hQiter n A (OMA.S_mo_332945.iter L n) (fun _ _ _ h => h)).unique
      (by rw [← Category.assoc, hinv, hhom]) (Category.comp_id _)
  have h2 : hom ≫ inv = 𝟙 B :=
    (hQq B q (fun _ _ _ h => h)).unique
      (by rw [← Category.assoc, hhom, hinv]) (Category.comp_id _)
  let e : B ≅ A := ⟨hom, inv, h2, h1⟩
  exact ⟨⟨e, hhom⟩, hH B A e⟩
