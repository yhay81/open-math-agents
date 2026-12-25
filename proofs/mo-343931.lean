import OMAStatements.S_mo_343931

theorem OMA.solution : type_of% @OMA.S_mo_343931.main := by
  refine ⟨?_, ?_⟩
  · intro I _ _ hcof F pull hpull_id hpull_comp R hR_refl hR_symm hR_trans hR_pull
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rintro ⟨i, x⟩; exact ⟨i, le_refl i, le_refl i, hR_refl i _⟩
      · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, h1, h2, h⟩; exact ⟨k, h2, h1, hR_symm k h⟩
      · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨l, z⟩ ⟨k1, h1i, h1j, hr1⟩ ⟨k2, h2j, h2l, hr2⟩
        rcases hcof k1 k2 with ⟨k, hk1, hk2⟩
        refine ⟨k, hk1.trans h1i, hk2.trans h2l, ?_⟩
        have ha := hR_pull hk1 hr1
        have hb := hR_pull hk2 hr2
        rw [hpull_comp hk1 h1i, hpull_comp hk1 h1j] at ha
        rw [hpull_comp hk2 h2j, hpull_comp hk2 h2l] at hb
        exact hR_trans k ha hb
    · intro Y g hgR hgpull
      refine ⟨Quotient.lift (fun p => g p.1 p.2) ?_, fun _ _ => rfl, ?_⟩
      · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, h1, h2, hr⟩
        have := hgR k hr
        rwa [hgpull h1 x, hgpull h2 y] at this
      · intro g' hg'
        funext q
        refine Quotient.inductionOn q ?_
        rintro ⟨i, x⟩
        exact hg' i x
    · intro hrefl i x y
      constructor
      · rintro ⟨k, h1, h2, hr⟩
        have heq : h1 = h2 := Subsingleton.elim _ _
        rw [heq] at hr
        exact hrefl h2 hr
      · intro hr
        exact ⟨i, le_refl i, le_refl i, by dsimp only; rw [hpull_id, hpull_id]; exact hr⟩
  · intro G A _ _ I K _ hcof
    constructor
    · rintro ⟨i, χ⟩; exact ⟨i, le_refl _, le_refl _, rfl⟩
    · rintro ⟨i, χ₁⟩ ⟨j, χ₂⟩ ⟨k, h1, h2, heq⟩; exact ⟨k, h2, h1, heq.symm⟩
    · rintro ⟨i, χ₁⟩ ⟨j, χ₂⟩ ⟨l, χ₃⟩ ⟨k1, h1i, h1j, heq1⟩ ⟨k2, h2j, h2l, heq2⟩
      rcases hcof k1 k2 with ⟨k, hk1, hk2⟩
      refine ⟨k, hk1.trans h1i, hk2.trans h2l, ?_⟩
      ext ⟨x, hx⟩
      have ha := congrArg (fun φ : K k1 →* A => φ ⟨x, hk1 hx⟩) heq1
      have hb := congrArg (fun φ : K k2 →* A => φ ⟨x, hk2 hx⟩) heq2
      exact ha.trans hb
