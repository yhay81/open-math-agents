import OMAStatements.S_mo_219695

/-!
# Proof of compactness of operators factoring through finite-dimensional normed spaces

A finite-dimensional real normed space `Z` is a `ProperSpace`, so every closed ball
`Metric.closedBall (0 : Z) r` is compact (`isCompact_closedBall`). Its image under a
continuous linear map `B : Z →L[ℝ] Y` is compact and closed. If `T = B.comp A`, then
`T '' Metric.closedBall 0 1 ⊆ B '' Metric.closedBall 0 ‖A‖`, so `closure (T '' closedBall 0 1)`
is a closed subset of a compact set, hence compact.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219695.main := by
  constructor
  · intro Z Y _ _ _ _ _ B
    have hcomp : IsCompact (B '' Metric.closedBall (0 : Z) 1) :=
      (isCompact_closedBall (0 : Z) 1).image B.continuous
    exact ⟨hcomp, by rwa [hcomp.isClosed.closure_eq]⟩
  · intro X Z Y _ _ _ _ _ _ _ T A B hT
    have hcomp : IsCompact (B '' Metric.closedBall (0 : Z) ‖A‖) :=
      (isCompact_closedBall (0 : Z) ‖A‖).image B.continuous
    have hsub : T '' Metric.closedBall (0 : X) 1 ⊆ B '' Metric.closedBall (0 : Z) ‖A‖ := by
      rintro y ⟨x, hx, rfl⟩
      rw [hT, ContinuousLinearMap.comp_apply]
      refine ⟨A x, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      calc
        ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
        _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg A)
        _ = ‖A‖ := mul_one ‖A‖
    exact hcomp.of_isClosed_subset isClosed_closure
      (closure_minimal hsub hcomp.isClosed)
