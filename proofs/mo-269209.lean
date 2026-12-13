import OMAStatements.S_mo_269209

open OMA.S_mo_269209

theorem OMA.solution : type_of% @OMA.S_mo_269209.main := by
  intro H G _ _ _ _ _ _ K ρ
  let toFun : gaugeGroup K ρ → kInvariantMaps K ρ := fun f =>
    ⟨⟨fun h => f.1 (Quotient.mk (bundleSetoid K ρ) (h, 1)),
      f.1.continuous.comp (continuous_quot_mk.comp (continuous_id.prodMk continuous_const))⟩,
      fun h k => by
        change f.1 (Quotient.mk (bundleSetoid K ρ) (h * (k : H), 1)) =
          (ρ k)⁻¹ * f.1 (Quotient.mk (bundleSetoid K ρ) (h, 1)) * ρ k
        have heq : Quotient.mk (bundleSetoid K ρ) (h * (k : H), (1 : G)) =
            rightAct K ρ (Quotient.mk (bundleSetoid K ρ) (h, 1)) (ρ k) := by
          change Quotient.mk (bundleSetoid K ρ) (h * (k : H), (1 : G)) =
            Quotient.mk (bundleSetoid K ρ) (h, 1 * ρ k)
          exact Quotient.sound ⟨k, by simp [mul_assoc], by simp⟩
        rw [heq]
        exact f.2 (Quotient.mk (bundleSetoid K ρ) (h, 1)) (ρ k)⟩
  let invFun : kInvariantMaps K ρ → gaugeGroup K ρ := fun α =>
    ⟨⟨Quotient.lift (fun x : H × G => x.2⁻¹ * α.1 x.1 * x.2) (fun x y ⟨k, h1, h2⟩ => by
        have hk := α.2 (x.1 * (k : H)⁻¹) k
        have hmul : x.1 * (k : H)⁻¹ * (k : H) = x.1 := by simp [mul_assoc]
        rw [hmul] at hk
        have hαy : α.1 y.1 = ρ k * α.1 x.1 * (ρ k)⁻¹ := by
          rw [h1, hk]
          simp [mul_assoc]
        rw [h2, hαy]
        simp [mul_assoc]),
      ((continuous_snd.inv.mul (α.1.continuous.comp continuous_fst)).mul
        continuous_snd).quotient_lift _⟩,
      fun p g' => by
        induction p using Quotient.ind with
        | _ x =>
          change (x.2 * g')⁻¹ * α.1 x.1 * (x.2 * g') =
            g'⁻¹ * (x.2⁻¹ * α.1 x.1 * x.2) * g'
          simp [mul_assoc]⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun f => by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro p
      induction p using Quotient.ind with
      | _ x =>
        change x.2⁻¹ * f.1 (Quotient.mk (bundleSetoid K ρ) (x.1, 1)) * x.2 =
          f.1 (Quotient.mk (bundleSetoid K ρ) x)
        have hact := f.2 (Quotient.mk (bundleSetoid K ρ) (x.1, 1)) x.2
        have hmk : rightAct K ρ (Quotient.mk (bundleSetoid K ρ) (x.1, 1)) x.2 =
            Quotient.mk (bundleSetoid K ρ) x := by
          change Quotient.mk (bundleSetoid K ρ) (x.1, 1 * x.2) = _
          simp
        rw [hmk] at hact
        exact hact.symm
    right_inv := fun α => by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro h
      change (1 : G)⁻¹ * α.1 h * 1 = α.1 h
      simp
    map_mul' := fun f₁ f₂ => by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro h
      rfl }⟩
