import OMAStatements.S_mo_244732

/-!
Proof for MathOverflow 244732: a category has all isomorphisms equal to identities iff it
is skeletal and every object has trivial automorphism group.
Credit: @yhay81
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_244732.main := by
  intro C _
  constructor
  · intro hgaunt
    refine ⟨?_, ?_⟩
    · intro X Y ⟨e⟩
      exact (hgaunt X Y e).1
    · intro X e
      obtain ⟨h, he⟩ := hgaunt X X e
      apply Iso.ext
      simpa using he
  · rintro ⟨hskel, haut⟩ X Y e
    have h : X = Y := hskel X Y ⟨e⟩
    subst h
    refine ⟨rfl, ?_⟩
    have he : e = Iso.refl X := haut X e
    rw [he]
    rfl
