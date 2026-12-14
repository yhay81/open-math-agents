import OMAStatements.S_mo_327817
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

open OMA.S_mo_327817

private lemma minSingularValue_add_smul_id_ge (𝕜 : Type) [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (A : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) (lam : 𝕜) :
    ‖lam‖ - ‖A‖ ≤ minSingularValue 𝕜 (A + lam • ContinuousLinearMap.id 𝕜 _) := by
  unfold minSingularValue
  refine le_csInf ?_ ?_
  · let v0 : EuclideanSpace 𝕜 (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : 𝕜)
    refine ⟨‖(A + lam • ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin n))) v0‖, v0, ?_, rfl⟩
    simp [v0]
  · rintro r ⟨v, hv, rfl⟩
    have h1 : ‖lam • v‖ ≤ ‖(A + lam • ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin n))) v‖ + ‖A v‖ := by
      have heq : lam • v = (A + lam • ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin n))) v - A v := by
        simp
      rw [heq]
      exact norm_sub_le _ _
    have h2 : ‖lam • v‖ = ‖lam‖ := by rw [norm_smul, hv, mul_one]
    have h3 : ‖A v‖ ≤ ‖A‖ := by
      simpa [hv] using A.le_opNorm v
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_327817.main :=
  ⟨fun _ hn A lam => minSingularValue_add_smul_id_ge ℝ hn A lam,
   fun _ hn A lam => minSingularValue_add_smul_id_ge ℂ hn A lam⟩
