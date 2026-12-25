import OMAStatements.S_mo_446300
import Mathlib

open CategoryTheory OMA.S_mo_446300

theorem OMA.solution : type_of% @OMA.S_mo_446300.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ M N C _ _ _ _ _ _ ρM ρN g f hcomm m hm
    change ρN (f m) = TensorProduct.tmul R (f m) g
    rw [← hcomm m, hm, LinearMap.rTensor_tmul]
  · intro R _ A M _ _ _ _ ε hε1
    let retr : TensorProduct R A M →ₗ[R] M :=
      (TensorProduct.lid R M).toLinearMap.comp (LinearMap.rTensor M ε)
    have hretr_inc : ∀ m : M, retr (amitsurInc A M m) = m := fun m => by
      change TensorProduct.lid R M (TensorProduct.tmul R (ε 1) m) = m
      rw [hε1, TensorProduct.lid_tmul, one_smul]
    let p : TensorProduct R (TensorProduct R A A) M →ₗ[R] TensorProduct R A M :=
      LinearMap.rTensor M
        ((TensorProduct.rid R A).toLinearMap.comp (LinearMap.lTensor A ε))
    have hp0 : ∀ x : TensorProduct R A M, p (amitsurD0 A M x) = x := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a m =>
        change TensorProduct.tmul R (TensorProduct.rid R A (TensorProduct.tmul R a (ε 1))) m =
          TensorProduct.tmul R a m
        rw [hε1, TensorProduct.rid_tmul, one_smul]
      | add x y hx hy => simp [map_add, hx, hy]
    have hp1 : ∀ x : TensorProduct R A M, p (amitsurD1 A M x) = amitsurInc A M (retr x) := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a m =>
        change TensorProduct.tmul R (TensorProduct.rid R A (TensorProduct.tmul R (1 : A) (ε a))) m =
          TensorProduct.tmul R (1 : A) (TensorProduct.lid R M (TensorProduct.tmul R (ε a) m))
        rw [TensorProduct.rid_tmul, TensorProduct.lid_tmul, TensorProduct.smul_tmul]
      | add x y hx hy => simp [map_add, hx, hy]
    have heq_comp : (amitsurD0 (R := R) A M).comp (amitsurInc (R := R) A M) =
        (amitsurD1 (R := R) A M).comp (amitsurInc (R := R) A M) := by
      apply LinearMap.ext; intro m
      rfl
    have hinj : Function.Injective (amitsurInc (R := R) A M) := fun m₁ m₂ h => by
      have := congrArg retr h
      rwa [hretr_inc, hretr_inc] at this
    refine ⟨heq_comp, hinj, fun x => ?_⟩
    constructor
    · intro hx
      have hpx : x = amitsurInc (R := R) A M (retr x) := by
        calc x = p (amitsurD0 (R := R) A M x) := (hp0 x).symm
          _ = p (amitsurD1 (R := R) A M x) := by rw [hx]
          _ = amitsurInc (R := R) A M (retr x) := hp1 x
      exact ⟨retr x, hpx.symm, fun m' hm' => hinj (hm'.trans hpx)⟩
    · rintro ⟨m, rfl, _⟩
      exact congrFun (congrArg DFunLike.coe heq_comp) m
  · intro 𝒞 _ 𝒟 _ ω α β X Y f
    exact ⟨Category.id_comp α, Category.comp_id α, rfl, (α.naturality f).symm⟩
