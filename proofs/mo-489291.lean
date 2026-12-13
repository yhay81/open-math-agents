import OMAStatements.S_mo_489291

open OMA.S_mo_489291

theorem OMA.solution : type_of% @OMA.S_mo_489291.main := by
  intro α f
  refine ⟨fun x => le_rfl, fun _ _ _ h1 h2 => le_trans h1 h2, fun x y => le_total (f x) (f y),
    InvImage.wf f wellFounded_lt, fun x y => lt_iff_le_not_ge, ?_⟩
  constructor
  · intro hanti x y hxy
    exact hanti x y (le_of_eq hxy) (le_of_eq hxy.symm)
  · intro hinj x y h1 h2
    exact hinj (le_antisymm h1 h2)
