import OMAStatements.S_mo_484670

theorem OMA.solution : type_of% @OMA.S_mo_484670.main := by
  intro V _ _ G _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact SimpleGraph.isSymm_lapMatrix (R := ℝ) (G := G)
  · intro x
    have hq : dotProduct x ((G.lapMatrix ℝ).mulVec x) =
        (∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0) / 2 := by
      simpa [Matrix.toLinearMap₂'_apply'] using SimpleGraph.lapMatrix_toLinearMap₂' ℝ G x
    constructor
    · rw [hq, one_div, div_eq_inv_mul]
    · rw [hq]
      positivity
  · exact SimpleGraph.lapMatrix_mulVec_const_eq_zero G
  · intro x
    exact SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj G
  · intro hconn x
    rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable G]
    constructor
    · intro h
      obtain ⟨v0⟩ := hconn.nonempty
      exact ⟨x v0, fun v => h v v0 (hconn v v0)⟩
    · rintro ⟨c, hc⟩ u v _
      rw [hc u, hc v]
