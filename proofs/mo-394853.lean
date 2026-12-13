import OMAStatements.S_mo_394853

open OMA.S_mo_394853

theorem OMA.solution : type_of% @OMA.S_mo_394853.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x
    unfold lorentz
    ring
  · intro p hp
    have h0 := hp ![1, 0, 0, 0]
    have h1 := hp ![0, 1, 0, 0]
    have h2 := hp ![0, 0, 1, 0]
    have h3 := hp ![0, 0, 0, 1]
    simp only [lorentz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    ext i
    match i with
    | 0 => simp; linarith
    | 1 => simp; linarith
    | 2 => simp; linarith
    | 3 => simp; linarith
  · refine ⟨![1, 0, 0, 0], ![0, 1, 0, 0], ?_, ?_⟩
    · simp [lorentz]
    · simp [lorentz]
  · intro m hm p
    simp only [massHyperboloidPos, Set.mem_ofPred_eq, lorentz]
    constructor
    · rintro ⟨hsq, hp0⟩
      have hnonneg : 0 ≤ m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by positivity
      have heq : p 0 ^ 2 = m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by linarith
      rw [← heq, Real.sqrt_sq hp0.le]
    · intro h0
      have hpos : 0 < m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by positivity
      have hsq : p 0 ^ 2 = m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
        rw [h0, Real.sq_sqrt hpos.le]
      exact ⟨by linarith, by rw [h0]; exact Real.sqrt_pos.mpr hpos⟩
