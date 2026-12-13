import OMAStatements.S_mo_120859

open OMA.S_mo_120859

theorem OMA.solution : type_of% @OMA.S_mo_120859.main := by
  intro G _ _ _
  have hmul : ContinuousMul C(Circle, G) := by
    refine ⟨ContinuousMap.continuous_of_continuous_uncurry _ ?_⟩
    exact (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd))
  have hinv : ContinuousInv C(Circle, G) := by
    refine ⟨ContinuousMap.continuous_of_continuous_uncurry _ ?_⟩
    exact continuous_eval.inv
  refine ⟨⟨⟩, continuous_eval_const (1 : Circle), ?_, ?_⟩
  · intro g
    exact ⟨ContinuousMap.const Circle g, rfl⟩
  · intro γ
    let ω : C(Circle, G) := ContinuousMap.const Circle (γ 1)⁻¹ * γ
    have hω : ω 1 = 1 := by
      change (γ 1)⁻¹ * γ 1 = 1
      exact inv_mul_cancel (γ 1)
    refine ⟨(γ 1, ⟨ω, hω⟩), ?_, ?_⟩
    · ext z
      change γ z = γ 1 * ((γ 1)⁻¹ * γ z)
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    · rintro ⟨g, ⟨ω', hω'⟩⟩ hγ
      have hg : g = γ 1 := by
        have h1 := congrArg (fun f : C(Circle, G) => f 1) hγ
        change γ 1 = g * ω' 1 at h1
        rw [hω', mul_one] at h1
        exact h1.symm
      subst hg
      have hωeq : ω' = ω := by
        ext z
        have hz := congrArg (fun f : C(Circle, G) => f z) hγ
        change γ z = γ 1 * ω' z at hz
        change ω' z = (γ 1)⁻¹ * γ z
        rw [hz, ← mul_assoc, inv_mul_cancel, one_mul]
      exact Prod.ext rfl (Subtype.ext hωeq)
