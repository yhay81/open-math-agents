import OMAStatements.S_mo_60205

open OMA.S_mo_60205

theorem OMA.solution : type_of% @OMA.S_mo_60205.main := by
  refine ⟨?_, ?_⟩
  · intro r
    have hcosh_ne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨t₁, z₁⟩ ⟨t₂, z₂⟩ h
        simp only [tubeToPlane, Prod.mk.injEq] at h
        exact Prod.ext (mul_left_cancel₀ hcosh_ne h.1) h.2
      · rintro ⟨u, v⟩
        refine ⟨(u / Real.cosh r, v), ?_⟩
        simp only [tubeToPlane, Prod.mk.injEq]
        exact ⟨mul_div_cancel₀ u hcosh_ne, trivial⟩
    · intro vt vz
      simp only [euclidMetric, tubeToPlane, fermiMetric]
      ring
  · intro r hr
    refine ⟨?_, ?_⟩
    · have h1 : HasDerivAt (fun ρ => Real.cosh ρ ^ 2) (2 * Real.cosh r ^ (2 - 1) * Real.sinh r) r :=
        (Real.hasDerivAt_cosh r).pow 2
      simpa using h1
    · have hc : 0 < Real.cosh r := Real.cosh_pos r
      have hs : 0 < Real.sinh r := Real.sinh_pos_iff.2 hr
      positivity
