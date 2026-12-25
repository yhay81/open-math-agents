import OMAStatements.S_mo_240298

theorem OMA.solution : type_of% @OMA.S_mo_240298.main := by
  intro mPos mNeg k q hsum
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have hk : k = 0 := by omega
    have hn : mNeg = 1 := by omega
    exact ⟨hk, hn, by simp [hn]⟩
  · intro hk hdet
    have hEvenNeg : Even mNeg := by
      rcases Nat.even_or_odd mNeg with he | ho
      · exact he
      · exfalso
        have : (-1 : ℤ) ^ mNeg = -1 := Odd.neg_one_pow ho
        omega
    obtain ⟨t, ht⟩ := hEvenNeg
    refine ⟨⟨11 - k - t, by omega⟩, by omega⟩
  · refine ⟨by ring, by ring, by ring⟩
