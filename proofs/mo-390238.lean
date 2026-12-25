import OMAStatements.S_mo_390238

theorem OMA.solution : type_of% @OMA.S_mo_390238.main := by
  intro G _ F f
  constructor
  · intro h x z
    have h1 := h x (z * (F x)⁻¹)
    simpa [mul_assoc] using h1
  · intro h x y
    have h1 := h x (y * F x)
    simpa [mul_assoc] using h1
