import OMAStatements.S_mo_195236

theorem OMA.solution : type_of% @OMA.S_mo_195236.main := by
  intro G _ CommPair rightAct leftAct
  have h1 : ∀ p : CommPair, rightAct 1 p = p := by
    rintro ⟨⟨g, h⟩, hgh⟩
    apply Subtype.ext; apply Prod.ext <;> simp [rightAct]
  have hmul : ∀ (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : CommPair),
      rightAct (M * N) p = rightAct N (rightAct M p) := by
    rintro M N ⟨⟨g, h⟩, hgh⟩
    have hc : ∀ a b : ℤ, h ^ a * g ^ b = g ^ b * h ^ a := fun a b =>
      (hgh.symm.zpow_left a |>.zpow_right b).eq
    apply Subtype.ext; apply Prod.ext
    · change g ^ ((M.1 * N.1) 0 0) * h ^ ((M.1 * N.1) 1 0) =
        (g ^ (M.1 0 0) * h ^ (M.1 1 0)) ^ (N.1 0 0) * (g ^ (M.1 0 1) * h ^ (M.1 1 1)) ^ (N.1 1 0)
      have h00 : (M.1 * N.1) 0 0 = M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h10 : (M.1 * N.1) 1 0 = M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h00, h10, zpow_add, zpow_add,
        (hgh.zpow_left _ |>.zpow_right _).mul_zpow,
        (hgh.zpow_left _ |>.zpow_right _).mul_zpow,
        ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
      calc g ^ (M.1 0 0 * N.1 0 0) * g ^ (M.1 0 1 * N.1 1 0) *
            (h ^ (M.1 1 0 * N.1 0 0) * h ^ (M.1 1 1 * N.1 1 0))
          = g ^ (M.1 0 0 * N.1 0 0) * (g ^ (M.1 0 1 * N.1 1 0) * h ^ (M.1 1 0 * N.1 0 0)) *
            h ^ (M.1 1 1 * N.1 1 0) := by group
        _ = g ^ (M.1 0 0 * N.1 0 0) * (h ^ (M.1 1 0 * N.1 0 0) * g ^ (M.1 0 1 * N.1 1 0)) *
            h ^ (M.1 1 1 * N.1 1 0) := by rw [(hc _ _).symm]
        _ = (g ^ (M.1 0 0 * N.1 0 0) * h ^ (M.1 1 0 * N.1 0 0)) *
            (g ^ (M.1 0 1 * N.1 1 0) * h ^ (M.1 1 1 * N.1 1 0)) := by group
    · change g ^ ((M.1 * N.1) 0 1) * h ^ ((M.1 * N.1) 1 1) =
        (g ^ (M.1 0 0) * h ^ (M.1 1 0)) ^ (N.1 0 1) * (g ^ (M.1 0 1) * h ^ (M.1 1 1)) ^ (N.1 1 1)
      have h01 : (M.1 * N.1) 0 1 = M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h11 : (M.1 * N.1) 1 1 = M.1 1 0 * N.1 0 1 + M.1 1 1 * N.1 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h01, h11, zpow_add, zpow_add,
        (hgh.zpow_left _ |>.zpow_right _).mul_zpow,
        (hgh.zpow_left _ |>.zpow_right _).mul_zpow,
        ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
      calc g ^ (M.1 0 0 * N.1 0 1) * g ^ (M.1 0 1 * N.1 1 1) *
            (h ^ (M.1 1 0 * N.1 0 1) * h ^ (M.1 1 1 * N.1 1 1))
          = g ^ (M.1 0 0 * N.1 0 1) * (g ^ (M.1 0 1 * N.1 1 1) * h ^ (M.1 1 0 * N.1 0 1)) *
            h ^ (M.1 1 1 * N.1 1 1) := by group
        _ = g ^ (M.1 0 0 * N.1 0 1) * (h ^ (M.1 1 0 * N.1 0 1) * g ^ (M.1 0 1 * N.1 1 1)) *
            h ^ (M.1 1 1 * N.1 1 1) := by rw [(hc _ _).symm]
        _ = (g ^ (M.1 0 0 * N.1 0 1) * h ^ (M.1 1 0 * N.1 0 1)) *
            (g ^ (M.1 0 1 * N.1 1 1) * h ^ (M.1 1 1 * N.1 1 1)) := by group
  have hl1 : ∀ p : CommPair, leftAct 1 p = p := fun p => by simp [leftAct, h1]
  have hlmul : ∀ (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : CommPair),
      leftAct (M * N) p = leftAct M (leftAct N p) := fun M N p => by
    dsimp only [leftAct]; rw [mul_inv_rev, hmul]
  refine ⟨h1, hmul, hl1, hlmul, ?_⟩
  intro X actX j hj isCocycle Form
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k ε hε M N p x
    rw [hε M N p, hj M N x, mul_zpow, mul_mul_mul_comm]
  · intro k ε
    refine ⟨fun _ _ _ => by simp,
      fun f hf g hg M p x => by simp only [Pi.add_apply, hf M p x, hg M p x, mul_add],
      fun c f hf M p x => by simp only [Pi.smul_apply, smul_eq_mul, hf M p x]; ring⟩
  · intro k1 k2 ε1 ε2 f1 f2 hf1 hf2 M p x
    dsimp only
    rw [hf1 M p x, hf2 M p x]
    simp only [zpow_add, Units.val_mul]
    ring
  · intro k ε u ε'
    refine ⟨fun f q => (u q.1 : ℂ) * f q, fun g q => ((u q.1)⁻¹ : ℂˣ) * g q,
      fun f => funext fun q => by simp,
      fun g => funext fun q => by simp,
      fun f hf M p x => ?_,
      fun g hg M p x => ?_⟩
    · dsimp only
      rw [hf M p x]
      simp only [ε', Units.val_mul]
      have hne : (u p : ℂ) ≠ 0 := (u p).ne_zero
      rw [show (((u p)⁻¹ : ℂˣ) : ℂ) = (u p : ℂ)⁻¹ by simp]
      field_simp [hne]
    · dsimp only
      rw [hg M p x]
      simp only [ε', Units.val_mul]
      have hne : (u (leftAct M p) : ℂ) ≠ 0 := (u (leftAct M p)).ne_zero
      have hne2 : (u p : ℂ) ≠ 0 := (u p).ne_zero
      rw [show (((u (leftAct M p))⁻¹ : ℂˣ) : ℂ) = (u (leftAct M p) : ℂ)⁻¹ by simp,
          show (((u p)⁻¹ : ℂˣ) : ℂ) = (u p : ℂ)⁻¹ by simp]
      field_simp [hne, hne2]
