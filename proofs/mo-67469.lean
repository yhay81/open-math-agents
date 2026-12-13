import OMAStatements.S_mo_67469

open OMA.S_mo_67469

theorem OMA.solution : type_of% @OMA.S_mo_67469.main := by
  intro G _ S
  have h1 : Subgroup.centralizer (Subgroup.closure S : Set G) = Subgroup.centralizer S := by
    ext g
    simp only [Subgroup.mem_centralizer_iff, SetLike.mem_coe]
    constructor
    · intro hg s hs
      exact hg s (Subgroup.subset_closure hs)
    · intro hg x hx
      refine Subgroup.closure_induction (p := fun y _ => y * g = g * y)
        (fun s hs => hg s hs) (by simp) (fun a b _ _ ha hb => ?_) (fun a _ ha => ?_) hx
      · rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
      · have h := congrArg (fun z => a⁻¹ * z * a⁻¹) ha.symm
        simpa [mul_assoc] using h
  refine ⟨h1, ?_⟩
  rw [h1]
  ext g
  simp [Subgroup.mem_iInf, Subgroup.mem_centralizer_iff]
