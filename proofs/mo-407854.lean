import OMAStatements.S_mo_407854

theorem OMA.solution : type_of% @OMA.S_mo_407854.main := by
  intro G _
  refine ⟨?_, Abelianization.ker_of G, ?_⟩
  · intro x
    exact QuotientGroup.induction_on x (fun g => ⟨g, rfl⟩)
  · intro A _
    have h : (fun (F : Abelianization G →* A) => F.comp Abelianization.of) =
        (Abelianization.lift (G := G) (A := A)).symm := rfl
    rw [h]
    exact (Abelianization.lift (G := G) (A := A)).symm.bijective
