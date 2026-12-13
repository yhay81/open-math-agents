import OMAStatements.S_mo_501691

theorem OMA.solution : type_of% @OMA.S_mo_501691.main := by
  intro A _ _ _ x hx
  have hsum : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_norm_lt_one hx
  have hunit : IsUnit (1 - x) := isUnit_one_sub_of_norm_lt_one hx
  refine ⟨hsum, hunit, ?_, ?_⟩
  · exact (Units.oneSub x hx).val_inv
  · exact (Units.oneSub x hx).inv_val
