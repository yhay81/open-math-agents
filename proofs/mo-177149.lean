import OMAStatements.S_mo_177149
import Mathlib.Analysis.Normed.Operator.Basic

theorem OMA.solution : type_of% @OMA.S_mo_177149.main := by
  intro E _ _
  have hproj : ∀ (P : E →L[ℝ] E), P.comp P = P → P ≠ 0 → (1 : ℝ) ≤ ‖P‖ := by
    intro P hP hne
    have hpos : 0 < ‖P‖ :=
      lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg P) fun h => hne <| by
        ext x
        have hx := ContinuousLinearMap.le_opNorm P x
        rw [← h, zero_mul] at hx
        exact norm_le_zero_iff.mp hx
    have hle : ‖P‖ ≤ ‖P‖ * ‖P‖ := by
      calc ‖P‖ = ‖P.comp P‖ := by rw [hP]
        _ ≤ ‖P‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le P P
    nlinarith
  refine ⟨hproj, ?_, ?_⟩
  · intro P hP
    dsimp only
    have hQ : (ContinuousLinearMap.id ℝ E - P).comp (ContinuousLinearMap.id ℝ E - P) =
        ContinuousLinearMap.id ℝ E - P := by
      ext x
      have hPx : P (P x) = P x := DFunLike.congr_fun hP x
      simp [hPx]
    refine ⟨hQ, fun hne => hproj _ hQ ?_⟩
    intro hzero
    exact hne (sub_eq_zero.mp hzero).symm
  · intro P B hP ⟨m, hm⟩ hB
    exact (hproj (P m) (hP m) hm).trans (hB m)
