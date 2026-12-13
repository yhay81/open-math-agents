import OMAStatements.S_mo_362442

theorem OMA.solution : type_of% @OMA.S_mo_362442.main := by
  intro R A B _ _ _ _ _ _ _ g ψ hψ_left hψ_right φ
  set b : B := φ 1 with hb_def
  have hφ_mul : ∀ x : A, φ x = MulOpposite.op x • b := by
    intro x
    have h1 : x = MulOpposite.op x • (1 : A) := by
      change x = 1 * x
      simp
    conv_lhs => rw [h1]
    rw [φ.map_smul, hb_def]
  have hψφ : ∀ x : A, ψ (φ x) = ψ b * x := by
    intro x
    rw [hφ_mul x, hψ_right]
  obtain ⟨v, hv⟩ : ∃ v : A, ψ (φ v) = 1 :=
    ⟨φ.symm (ψ.symm 1), by simp⟩
  have huv : ψ b * v = 1 := by
    simpa [hψφ] using hv
  have hvu : v * ψ b = 1 := by
    have h1 : ψ (φ (v * ψ b)) = ψ (φ 1) := by
      calc ψ (φ (v * ψ b)) = ψ b * (v * ψ b) := hψφ (v * ψ b)
        _ = (ψ b * v) * ψ b := (mul_assoc _ _ _).symm
        _ = ψ b := by rw [huv, one_mul]
        _ = ψ (φ 1) := rfl
    exact φ.injective (ψ.injective h1)
  let u : Aˣ := ⟨ψ b, v, huv, hvu⟩
  let f : A ≃ₐ[R] A :=
    { toFun := fun a => (↑u⁻¹ : A) * g a * (↑u : A)
      invFun := fun a => g.symm ((↑u : A) * a * (↑u⁻¹ : A))
      left_inv := fun a => by
        dsimp only
        have h : (↑u : A) * ((↑u⁻¹ : A) * g a * (↑u : A)) * (↑u⁻¹ : A) = g a := by
          calc
            (↑u : A) * ((↑u⁻¹ : A) * g a * (↑u : A)) * (↑u⁻¹ : A)
                = ((↑u : A) * (↑u⁻¹ : A)) * g a * ((↑u : A) * (↑u⁻¹ : A)) := by
                  simp only [mul_assoc]
            _ = g a := by simp only [Units.mul_inv, one_mul, mul_one]
        rw [h, g.symm_apply_apply]
      right_inv := fun a => by
        dsimp only
        rw [g.apply_symm_apply]
        calc
          (↑u⁻¹ : A) * ((↑u : A) * a * (↑u⁻¹ : A)) * (↑u : A)
              = ((↑u⁻¹ : A) * (↑u : A)) * a * ((↑u⁻¹ : A) * (↑u : A)) := by
                simp only [mul_assoc]
          _ = a := by simp only [Units.inv_mul, one_mul, mul_one]
      map_mul' := fun a₁ a₂ => by
        rw [map_mul]
        calc
          (↑u⁻¹ : A) * (g a₁ * g a₂) * (↑u : A)
              = (↑u⁻¹ : A) * g a₁ * ((↑u : A) * (↑u⁻¹ : A)) * g a₂ * (↑u : A) := by
                simp only [Units.mul_inv, mul_one, mul_assoc]
          _ = ((↑u⁻¹ : A) * g a₁ * (↑u : A)) * ((↑u⁻¹ : A) * g a₂ * (↑u : A)) := by
                simp only [mul_assoc]
      map_add' := fun a₁ a₂ => by
        rw [map_add, mul_add, add_mul]
      commutes' := fun r => by
        rw [g.commutes, mul_assoc, Algebra.commutes, ← mul_assoc, Units.inv_mul, one_mul] }
  have hf_eq : ∀ a : A, f a = φ.symm (a • b) := by
    intro a
    apply φ.injective
    apply ψ.injective
    rw [φ.apply_symm_apply, hψ_left, hψφ]
    change ψ b * ((↑u⁻¹ : A) * g a * (↑u : A)) = g a * ψ b
    have hu_val : (↑u : A) = ψ b := rfl
    rw [← hu_val, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨f, hf_eq, ⟨u, fun _ => rfl⟩, ?_, ?_⟩
  · intro a x c
    have h_ab : a • b = MulOpposite.op (f a) • b := by
      rw [← hφ_mul (f a), hf_eq a, φ.apply_symm_apply]
    rw [hφ_mul (f a * x * c), hφ_mul x]
    have hop : MulOpposite.op (f a * x * c) =
        MulOpposite.op c * (MulOpposite.op x * MulOpposite.op (f a)) := by
      simp [MulOpposite.op_mul, mul_assoc]
    rw [hop, mul_smul, mul_smul, ← h_ab, ← smul_comm a (MulOpposite.op x),
      ← smul_comm a (MulOpposite.op c)]
  · intro y
    refine ⟨φ.symm y, ?_⟩
    rw [← hφ_mul, φ.apply_symm_apply]
