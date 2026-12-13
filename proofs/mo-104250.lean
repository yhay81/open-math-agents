import OMAStatements.S_mo_104250
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_104250.main := by
  intro V _ _ J hJ
  dsimp only
  set Jc : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) := J.baseChange ℂ
  have hJc2 : ∀ w : ℂ ⊗[ℝ] V, Jc (Jc w) = -w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul z v =>
      simp only [Jc, LinearMap.baseChange_tmul, hJ, TensorProduct.tmul_neg]
    | add x y hx hy =>
      simp only [map_add, hx, hy, neg_add]
  refine ⟨hJc2, fun w => Jc.map_smul Complex.I w, fun w => ?_⟩
  rw [Jc.map_smul, smul_smul, Complex.I_mul_I, hJc2, neg_one_smul, neg_neg]
