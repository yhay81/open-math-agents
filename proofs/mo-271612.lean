import OMAStatements.S_mo_271612

open Module

theorem OMA.solution : type_of% @OMA.S_mo_271612.main := by
  intro K V₀ V₁ V₂ V₃ V₄ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d₀ d₁ d₂ d₃ hinj e1 e2 e3 hsurj
    h0 h1 h2 h3 h4
  have r0 : finrank K (LinearMap.range d₀) = 6 := by
    rw [LinearMap.finrank_range_of_inj hinj, h0]
  have r3 : finrank K (LinearMap.range d₃) = 6 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, h4]
  have n1 := LinearMap.finrank_range_add_finrank_ker d₁
  have n2 := LinearMap.finrank_range_add_finrank_ker d₂
  have n3 := LinearMap.finrank_range_add_finrank_ker d₃
  rw [← e1] at n1
  rw [← e2] at n2
  rw [← e3] at n3
  rw [← e1]
  omega
