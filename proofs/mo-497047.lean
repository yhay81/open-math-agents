import OMAStatements.S_mo_497047
import Mathlib.Algebra.Module.Equiv.Basic

theorem OMA.solution : type_of% @OMA.S_mo_497047.main := by
  intro R _
  refine ⟨
    { toFun := fun φ =>
        { val := φ 1
          inv := φ.symm 1
          val_inv := by
            have h := φ.apply_symm_apply 1
            have hs : φ (φ.symm 1) = φ (φ.symm 1 • (1 : R)) := by simp
            rw [hs, map_smul, smul_eq_mul, mul_comm] at h
            exact h
          inv_val := by
            have h := φ.symm_apply_apply 1
            have hs : φ.symm (φ 1) = φ.symm (φ 1 • (1 : R)) := by simp
            rw [hs, map_smul, smul_eq_mul, mul_comm] at h
            exact h }
      invFun := fun u =>
        { toFun := fun x => (u : R) * x
          map_add' := fun x y => mul_add (u : R) x y
          map_smul' := fun r x => by
            simp only [smul_eq_mul, RingHom.id_apply]
            rw [mul_left_comm]
          invFun := fun x => (u⁻¹ : Rˣ) * x
          left_inv := fun x => by
            dsimp only
            rw [← mul_assoc]
            simp
          right_inv := fun x => by
            dsimp only
            rw [← mul_assoc]
            simp }
      left_inv := fun φ => by
        ext x
        change φ 1 * x = φ x
        have hx : φ x = φ (x • (1 : R)) := by simp
        rw [hx, map_smul, smul_eq_mul, mul_comm]
      right_inv := fun u => by
        ext
        change (u : R) * 1 = (u : R)
        exact mul_one (u : R)
      map_mul' := fun φ ψ => by
        ext
        change φ (ψ 1) = φ 1 * ψ 1
        have h : φ (ψ 1) = φ (ψ 1 • (1 : R)) := by simp
        rw [h, map_smul, smul_eq_mul, mul_comm] },
    fun φ => rfl⟩
