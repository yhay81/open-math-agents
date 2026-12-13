import OMAStatements.S_mo_490872

theorem OMA.solution : type_of% @OMA.S_mo_490872.main := by
  intro H _ G L
  let ι : G ⧸ L.subgroupOf G → H ⧸ L :=
    Quotient.lift (fun g : G => ((g : H) : H ⧸ L)) fun g₁ g₂ h => by
      have h' : g₁⁻¹ * g₂ ∈ L.subgroupOf G := QuotientGroup.leftRel_apply.mp h
      apply Quotient.sound
      exact QuotientGroup.leftRel_apply.mpr h'
  refine ⟨ι, ⟨fun _ => rfl, ?_, ?_⟩, ?_⟩
  · intro g q
    refine Quotient.inductionOn' q fun x => ?_
    rfl
  · intro q₁ q₂ h
    refine Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ h => ?_) h
    have hL : (g₁ : H)⁻¹ * (g₂ : H) ∈ L :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact h)
    apply Quotient.sound
    exact QuotientGroup.leftRel_apply.mpr hL
  · intro ι' ⟨hι', _, _⟩
    funext q
    refine Quotient.inductionOn' q fun g => ?_
    exact hι' g
