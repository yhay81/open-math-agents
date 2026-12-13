import OMAStatements.S_mo_473687

-- Problem: The Balmer spectrum and the thick tensor ideals of the derived category of a Hopf algebra (MathOverflow 473687)
-- Proves the Hopf algebra module structures on M ⊗_k N, k, M*, and H-equivariance of ev : M* ⊗_k M → k.

open OMA.S_mo_473687 in
theorem OMA.solution : type_of% @OMA.S_mo_473687.main := by
  intro k H _ _ _ M N _ _ _ _ _ _ _ _
  have hmod_one : ∀ (X : Type) [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
      (x : X), modRep k H X 1 x = x := fun X _ _ _ _ x => one_smul H x
  have hmod_mul : ∀ (X : Type) [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
      (a b : H) (x : X), modRep k H X (a * b) x = modRep k H X a (modRep k H X b x) :=
    fun X _ _ _ _ a b x => mul_smul a b x
  have htensor_one :
      tensorAct k H M N (modRep k H M) (modRep k H N) 1 = LinearMap.id := by
    apply TensorProduct.ext'
    intro m n
    simp only [tensorAct, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.map_tmul,
      LinearMap.id_coe, id_eq, hmod_one]
  have htensor_mul : ∀ h₁ h₂ : H,
      tensorAct k H M N (modRep k H M) (modRep k H N) (h₁ * h₂) =
        (tensorAct k H M N (modRep k H M) (modRep k H N) h₁).comp
          (tensorAct k H M N (modRep k H M) (modRep k H N) h₂) := by
    intro h₁ h₂
    let L : TensorProduct k H H →ₗ[k] (TensorProduct k M N →ₗ[k] TensorProduct k M N) :=
      TensorProduct.lift
        (LinearMap.mk₂ k (fun a b => TensorProduct.map (modRep k H M a) (modRep k H N b))
          (fun a₁ a₂ b => by apply TensorProduct.ext'; intro m n; simp [TensorProduct.add_tmul])
          (fun c a b => by apply TensorProduct.ext'; intro m n; simp [TensorProduct.smul_tmul'])
          (fun a b₁ b₂ => by apply TensorProduct.ext'; intro m n; simp [TensorProduct.tmul_add])
          (fun c a b => by apply TensorProduct.ext'; intro m n; simp [TensorProduct.tmul_smul]))
    have hL_mul : ∀ x y : TensorProduct k H H, L (x * y) = (L x).comp (L y) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ =>
        rw [add_mul, map_add, map_add, LinearMap.add_comp, ih₁, ih₂]
      | tmul a₁ b₁ =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y₁ y₂ ih₁ ih₂ =>
          rw [mul_add, map_add, map_add, LinearMap.comp_add, ih₁, ih₂]
        | tmul a₂ b₂ =>
          apply TensorProduct.ext'
          intro m n
          simp only [L, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lift.tmul,
            LinearMap.mk₂_apply, TensorProduct.map_tmul, LinearMap.comp_apply, hmod_mul]
    change L (Coalgebra.comul (R := k) (h₁ * h₂)) =
      (L (Coalgebra.comul (R := k) h₁)).comp (L (Coalgebra.comul (R := k) h₂))
    rw [Bialgebra.comul_mul, hL_mul]
  have hdual_one : dualRep k H M 1 = LinearMap.id := by
    ext f m
    simp [dualRep, HopfAlgebra.antipode_one, hmod_one]
  have hdual_mul : ∀ h₁ h₂ : H,
      dualRep k H M (h₁ * h₂) = (dualRep k H M h₁).comp (dualRep k H M h₂) := by
    intro h₁ h₂
    ext f m
    simp [dualRep, HopfAlgebra.antipode_mul_antidistrib, hmod_mul]
  have heval : ∀ (h : H) (t : TensorProduct k (M →ₗ[k] k) M),
      evalMap k M (tensorAct k H (M →ₗ[k] k) M (dualRep k H M) (modRep k H M) h t) =
        Coalgebra.counit (R := k) h * evalMap k M t := by
    intro h t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂, mul_add]
    | tmul f m =>
      let r := Coalgebra.Repr.arbitrary k h
      have hcomul : Coalgebra.comul (R := k) h =
          ∑ i ∈ r.index, TensorProduct.tmul k (r.left i) (r.right i) := r.eq.symm
      rw [tensorAct, hcomul, map_sum]
      simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.map_tmul]
      have hterm : ∀ i ∈ r.index,
          evalMap k M (TensorProduct.tmul k (dualRep k H M (r.left i) f) (modRep k H M (r.right i) m)) =
            f ((HopfAlgebra.antipode k (r.left i) * r.right i) • m) := by
        intro i _
        simp [evalMap, dualRep, modRep, mul_smul]
      have hsum_smul : ∀ (s : Finset (H × H)) (g : H × H → H),
          ∑ i ∈ s, g i • m = (∑ i ∈ s, g i) • m := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp [ih, add_smul]
      rw [Finset.sum_congr rfl hterm, ← map_sum, hsum_smul,
        HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit r, algebraMap_smul, map_smul,
        smul_eq_mul]
      simp [evalMap]
  exact ⟨⟨htensor_one, htensor_mul⟩,
    ⟨Bialgebra.counit_one, fun h₁ h₂ => Bialgebra.counit_mul h₁ h₂⟩,
    ⟨hdual_one, hdual_mul⟩,
    heval⟩
