import OMAStatements.S_mo_419970

theorem OMA.solution : type_of% @OMA.S_mo_419970.main := fun p k n hp => by
  obtain ⟨q, hq, hnq, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := p ^ k) n
    (pow_ne_zero _ hp.ne_zero)
  exact ⟨q, hq, hnq, hmod⟩
