import OMAStatements.S_mo_365136

open OMA.S_mo_365136

theorem OMA.solution : type_of% @OMA.S_mo_365136.main := by
  intro k G _ _
  let invHom : G →* (MonoidAlgebra k G)ᵐᵒᵖ :=
    { toFun := fun g => MulOpposite.op (MonoidAlgebra.of k G g⁻¹)
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun g h => by
        simp only [mul_inv_rev, map_mul, MulOpposite.op_mul] }
  let f : MonoidAlgebra k G →ₐ[k] (MonoidAlgebra k G)ᵐᵒᵖ :=
    MonoidAlgebra.lift k (MonoidAlgebra k G)ᵐᵒᵖ G invHom
  have hf_single : ∀ (g : G) (c : k),
      f (MonoidAlgebra.single g c) = MulOpposite.op (MonoidAlgebra.single g⁻¹ c) := by
    intro g c
    rw [MonoidAlgebra.lift_single]
    simp [invHom, MonoidAlgebra.of_apply, ← MulOpposite.op_smul, MonoidAlgebra.smul_single]
  have hinv : ∀ x : MonoidAlgebra k G, MulOpposite.unop (f (MulOpposite.unop (f x))) = x := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      simp [f, invHom]
    | add x y hx hy =>
      simp [map_add, hx, hy]
    | smul c x hx =>
      simp [map_smul, hx]
  let e : MonoidAlgebra k G ≃ₐ[k] (MonoidAlgebra k G)ᵐᵒᵖ :=
    { f with
      invFun := fun y => MulOpposite.unop (f (MulOpposite.unop y))
      left_inv := hinv
      right_inv := fun y => by
        have h := congrArg MulOpposite.op (hinv (MulOpposite.unop y))
        simpa [MulOpposite.op_unop] using h }
  exact ⟨e, hf_single, hinv⟩
