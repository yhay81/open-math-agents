import OMAStatements.S_mo_498665

theorem OMA.solution : type_of% @OMA.S_mo_498665.main := by
  intro k _ C _
  refine ⟨?_, ?_⟩
  · intro x y f g
    simp only [OMA.S_mo_498665.univTrace, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    exact Submodule.subset_span ⟨x, y, f, g, rfl⟩
  · intro M _ _ τ hτ
    let Ψ : OMA.S_mo_498665.BarZero C →ₗ[k] M :=
      DirectSum.toModule k C.Obj M τ
    have hker : OMA.S_mo_498665.barBoundary C ≤ LinearMap.ker Ψ := by
      rw [OMA.S_mo_498665.barBoundary, Submodule.span_le]
      rintro v ⟨x, y, f, g, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Ψ,
        OMA.S_mo_498665.barZeroIncl, DirectSum.toModule_lof]
      rw [hτ x y f g, sub_self]
    let Φ : OMA.S_mo_498665.HH0 C →ₗ[k] M :=
      Submodule.liftQ (OMA.S_mo_498665.barBoundary C) Ψ hker
    refine ⟨Φ, ?_, ?_⟩
    · intro x
      ext e
      simp only [LinearMap.comp_apply, OMA.S_mo_498665.univTrace, Φ, Ψ,
        Submodule.liftQ_apply, Submodule.mkQ_apply, OMA.S_mo_498665.barZeroIncl,
        DirectSum.toModule_lof]
    · intro Φ' hΦ'
      apply Submodule.linearMap_qext
      apply DirectSum.linearMap_ext
      intro x
      ext e
      have hx := LinearMap.congr_fun (hΦ' x) e
      simpa only [LinearMap.comp_apply, OMA.S_mo_498665.univTrace, Φ, Ψ,
        Submodule.liftQ_apply, Submodule.mkQ_apply, OMA.S_mo_498665.barZeroIncl,
        DirectSum.toModule_lof] using hx
