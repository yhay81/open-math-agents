import OMAStatements.S_mo_160824
import Mathlib

open OMA.S_mo_160824 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_160824.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ x y
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [unip2]
    · apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [unip2, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [unip2, Matrix.det_fin_two]
    · intro h
      simpa [unip2] using congrFun (congrFun h 0) 1
  · intro k R V _ _ _ π ψ htriv ⟨x, hx⟩
    rw [Submodule.eq_bot_iff]
    intro ℓ hℓ
    apply LinearMap.ext; intro v
    have h1 : ℓ v = ψ x * ℓ v := by
      have := hℓ x v
      rwa [htriv x, LinearMap.id_apply] at this
    have h2 : (1 - ψ x) * ℓ v = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hx.symm)
  · intro k R G V _ _ _ _ ι π ψ T hright hleft x v
    change T (π x v) 1 = ψ x * T v 1
    rw [hright v x 1, one_mul, ← mul_one (ι x), hleft v x 1]
