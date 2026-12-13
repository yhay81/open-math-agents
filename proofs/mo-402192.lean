import OMAStatements.S_mo_402192

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_402192.main := by
  intro A B C _ _ _
  let toFun : (TensorProduct ℤ A B →+ C) → (A →+ (B →+ C)) := fun φ =>
    { toFun := fun a =>
        { toFun := fun b => φ (a ⊗ₜ[ℤ] b)
          map_zero' := by simp
          map_add' := fun b₁ b₂ => by rw [TensorProduct.tmul_add, map_add] }
      map_zero' := by ext b; simp
      map_add' := fun a₁ a₂ => by ext b; simp [TensorProduct.add_tmul] }
  let invFun : (A →+ (B →+ C)) → (TensorProduct ℤ A B →+ C) := fun ψ =>
    (TensorProduct.lift
      { toFun := fun a => (ψ a).toIntLinearMap
        map_add' := fun a₁ a₂ => by ext b; simp
        map_smul' := fun n a => by
          ext b
          change (ψ (n • a)) b = n • (ψ a) b
          rw [map_zsmul]; rfl }).toAddMonoidHom
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun φ => by
      apply AddMonoidHom.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add x y hx hy => simp [map_add, hx, hy]
    right_inv := fun ψ => by
      ext a b
      rfl
  }, fun _ _ _ => rfl⟩
