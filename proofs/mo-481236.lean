import OMAStatements.S_mo_481236
import Mathlib

open OMA.S_mo_481236
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_481236.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S _ _ _ M N _ _ _ _ _ _
    let toF : (S ⊗[R] M →ₗ[S] N) → (M →ₗ[R] N) := fun f =>
      { toFun := fun m => f (1 ⊗ₜ[R] m)
        map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add]
        map_smul' := fun r x => by
          change f (1 ⊗ₜ[R] (r • x)) = r • f (1 ⊗ₜ[R] x)
          rw [TensorProduct.tmul_smul, ← algebraMap_smul S r, map_smul, algebraMap_smul] }
    let mkInv : (M →ₗ[R] N) → (S ⊗[R] M →ₗ[S] N) := fun g =>
      let lin : S ⊗[R] M →ₗ[R] N := TensorProduct.lift
        { toFun := fun s =>
            { toFun := fun m => s • g m
              map_add' := fun x y => by rw [map_add, smul_add]
              map_smul' := fun r x => by
                change s • g (r • x) = r • (s • g x)
                rw [map_smul, ← algebraMap_smul S r, ← algebraMap_smul S r,
                  ← mul_smul, mul_comm, mul_smul] }
          map_add' := fun s1 s2 => by ext m; exact add_smul s1 s2 (g m)
          map_smul' := fun r s => by
            ext m
            change (r • s) • g m = r • (s • g m)
            rw [smul_assoc] }
      { toFun := lin
        map_add' := map_add lin
        map_smul' := fun s x => by
          change lin (s • x) = s • lin x
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul t m =>
            rw [TensorProduct.smul_tmul', smul_eq_mul]
            change (s * t) • g m = s • (t • g m)
            rw [mul_smul]
          | add x y ihx ihy =>
            rw [smul_add, map_add, map_add, smul_add, ihx, ihy] }
    refine ⟨{ toFun := toF, invFun := mkInv, left_inv := ?_, right_inv := ?_ }⟩
    · intro f
      apply LinearMap.ext; intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s m =>
        change s • f (1 ⊗ₜ[R] m) = f (s ⊗ₜ[R] m)
        rw [← map_smul]
        congr 1
        simp [TensorProduct.smul_tmul']
      | add x y ihx ihy =>
        rw [map_add, map_add, ihx, ihy]
    · intro g
      apply LinearMap.ext; intro m
      change (1 : S) • g m = g m
      exact one_smul S (g m)
  · intro R S T M _ _ _ _ _ _ _ _ _
    exact ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M⟩
  · intro R S M _ _ _ _
    dsimp only
    have h12 : ((1 : R), (0 : S)) + ((0 : R), (1 : S)) = 1 := by ext <;> simp
    have h11 : ((1 : R), (0 : S)) * ((1 : R), (0 : S)) = (1, 0) := by ext <;> simp
    have h22 : ((0 : R), (1 : S)) * ((0 : R), (1 : S)) = (0, 1) := by ext <;> simp
    have h0 : ((1 : R), (0 : S)) * ((0 : R), (1 : S)) = 0 := by ext <;> simp
    have h0' : ((0 : R), (1 : S)) * ((1 : R), (0 : S)) = 0 := by ext <;> simp
    refine ⟨h12, h11, h22, h0, fun m => ?_, fun m hm1 hm2 => ?_, fun m => ?_⟩
    · rw [← add_smul, h12, one_smul]
    · rw [show m = ((1 : R), (0 : S)) • m + ((0 : R), (1 : S)) • m by
        rw [← add_smul, h12, one_smul], hm1, hm2, add_zero]
    · exact ⟨by rw [← mul_smul, h0, zero_smul], by rw [← mul_smul, h0', zero_smul]⟩
  · intro R S M N _ _ _ _ _ _ hM hN f
    ext m
    have h12 : ((1 : R), (0 : S)) + ((0 : R), (1 : S)) = 1 := by ext <;> simp
    calc f m = f (((1 : R), (0 : S)) • m + ((0 : R), (1 : S)) • m) := by
          rw [← add_smul, h12, one_smul]
      _ = ((1 : R), (0 : S)) • f m + f (((0 : R), (1 : S)) • m) := by
          rw [map_add, map_smul]
      _ = 0 := by rw [hN (f m), hM m, map_zero, add_zero]
