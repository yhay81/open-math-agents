import OMAStatements.S_mo_121786

open OMA.S_mo_121786

theorem OMA.solution : type_of% @OMA.S_mo_121786.main := by
  intro W E F _ _ _ _ _ _ J hJ f
  have hf_eq : ∀ w₁ w₂ : W, J w₁ = J w₂ → f w₁ = f w₂ := by
    intro w₁ w₂ h
    have h0 : ‖w₁ - w₂‖ = 0 := by
      rw [← hJ (w₁ - w₂), map_sub, h, sub_self, norm_zero]
    have hle : ‖f (w₁ - w₂)‖ ≤ 0 := by
      calc ‖f (w₁ - w₂)‖ ≤ ‖f‖ * ‖w₁ - w₂‖ := f.le_opNorm (w₁ - w₂)
        _ = 0 := by rw [h0, mul_zero]
    have hsub : f (w₁ - w₂) = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub
  let p : Subspace ℝ (E × F) := LinearMap.range J.toLinearMap
  have h_ex : ∀ x : p, ∃ w : W, J w = x.1 := fun x => x.2
  let fp_lin : p →ₗ[ℝ] ℝ :=
    { toFun := fun x => f (Classical.choose (h_ex x))
      map_add' := fun x y => by
        have hx := Classical.choose_spec (h_ex x)
        have hy := Classical.choose_spec (h_ex y)
        have hxy := Classical.choose_spec (h_ex (x + y))
        rw [← map_add]
        apply hf_eq
        rw [hxy, map_add, hx, hy]
        rfl
      map_smul' := fun r x => by
        have hx := Classical.choose_spec (h_ex x)
        have hrx := Classical.choose_spec (h_ex (r • x))
        simp only [RingHom.id_apply]
        rw [← map_smul]
        apply hf_eq
        rw [hrx, map_smul, hx]
        rfl }
  let fp : StrongDual ℝ p :=
    fp_lin.mkContinuous ‖f‖ (fun x => by
      have hx := Classical.choose_spec (h_ex x)
      change ‖f (Classical.choose (h_ex x))‖ ≤ ‖f‖ * ‖x‖
      calc ‖f (Classical.choose (h_ex x))‖
          ≤ ‖f‖ * ‖Classical.choose (h_ex x)‖ := f.le_opNorm _
        _ = ‖f‖ * ‖J (Classical.choose (h_ex x))‖ := by rw [hJ]
        _ = ‖f‖ * ‖x‖ := by rw [hx]; rfl)
  have hfp_norm : ‖fp‖ ≤ ‖f‖ := fp_lin.mkContinuous_norm_le (norm_nonneg f) _
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq p fp
  have hg_le : ‖g‖ ≤ ‖f‖ := hg_norm.le.trans hfp_norm
  let ψ₀ : E →L[ℝ] ℝ := g.comp (ContinuousLinearMap.inl ℝ E F)
  let ψ₁ : F →L[ℝ] ℝ := g.comp (ContinuousLinearMap.inr ℝ E F)
  have hg_split : ∀ x : E × F, g x = ψ₀ x.1 + ψ₁ x.2 := by
    intro x
    have hx : x = ContinuousLinearMap.inl ℝ E F x.1 + ContinuousLinearMap.inr ℝ E F x.2 := by
      ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add]
    rfl
  refine ⟨ψ₀, ψ₁, ?_, ?_, ?_, ?_⟩
  · intro w
    have hmem : J w ∈ p := ⟨w, rfl⟩
    have h1 := hg_ext ⟨J w, hmem⟩
    have h2 : fp ⟨J w, hmem⟩ = f w := by
      change f (Classical.choose (h_ex ⟨J w, hmem⟩)) = f w
      exact hf_eq _ _ (Classical.choose_spec (h_ex ⟨J w, hmem⟩))
    rw [← h2, ← h1, hg_split (J w)]
  · apply ψ₀.opNorm_le_bound (norm_nonneg f)
    intro e
    calc ‖ψ₀ e‖ = ‖g (e, 0)‖ := rfl
      _ ≤ ‖g‖ * ‖(e, (0 : F))‖ := g.le_opNorm (e, 0)
      _ ≤ ‖f‖ * ‖(e, (0 : F))‖ := mul_le_mul_of_nonneg_right hg_le (norm_nonneg _)
      _ = ‖f‖ * ‖e‖ := by simp [Prod.norm_def]
  · apply ψ₁.opNorm_le_bound (norm_nonneg f)
    intro y
    calc ‖ψ₁ y‖ = ‖g (0, y)‖ := rfl
      _ ≤ ‖g‖ * ‖((0 : E), y)‖ := g.le_opNorm (0, y)
      _ ≤ ‖f‖ * ‖((0 : E), y)‖ := mul_le_mul_of_nonneg_right hg_le (norm_nonneg _)
      _ = ‖f‖ * ‖y‖ := by simp [Prod.norm_def]
  · intro x
    rw [← hg_split x, ← Real.norm_eq_abs]
    calc ‖g x‖ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
      _ ≤ ‖f‖ * ‖x‖ := mul_le_mul_of_nonneg_right hg_le (norm_nonneg x)
