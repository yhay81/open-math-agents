import OMAStatements.S_mo_424658

-- Problem: Adjoint quotient G / Z(G) embeds as a normal subgroup of Aut(G) (MathOverflow 424658)
-- Upstream: statements/mo-424658.lean (declaration OMA.S_mo_424658.main)
-- Credit: @yhay81

open OMA.S_mo_424658 in
theorem OMA.solution : type_of% @OMA.S_mo_424658.main := by
  intro G _
  have hker : (MulAut.conj (G := G)).ker = Subgroup.center G := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h x
      have hx : g * x * g⁻¹ = x := by
        simpa [MulAut.conj_apply] using congrArg (fun φ : MulAut G => φ x) h
      calc x * g = (g * x * g⁻¹) * g := by rw [hx]
        _ = g * x := by rw [mul_assoc, inv_mul_cancel, mul_one]
    · intro h
      ext x
      change g * x * g⁻¹ = x
      rw [← h x, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨hker, ?_, ?_⟩
  · let Φ : (G ⧸ Subgroup.center G) →* MulAut G :=
      QuotientGroup.lift (Subgroup.center G) (MulAut.conj (G := G)) (by rw [← hker])
    refine ⟨Φ, ?_, ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [MonoidHom.mem_ker] at hq
      have hg : g ∈ Subgroup.center G := by
        rw [← hker, MonoidHom.mem_ker]
        exact hq
      rw [Subgroup.mem_bot]
      exact (QuotientGroup.eq_one_iff g).2 hg
    · ext φ
      simp only [MonoidHom.mem_range]
      constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨g, rfl⟩
      · rintro ⟨g, rfl⟩
        exact ⟨(g : G ⧸ Subgroup.center G), rfl⟩
  · refine ⟨fun ψ hψ φ => ?_⟩
    rcases hψ with ⟨g, rfl⟩
    refine ⟨φ g, ?_⟩
    ext x
    change φ g * x * (φ g)⁻¹ = φ (g * φ.symm x * g⁻¹)
    simp [map_mul, map_inv]
