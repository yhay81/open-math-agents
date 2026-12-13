import OMAStatements.S_mo_244271
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem OMA.solution : type_of% @OMA.S_mo_244271.main := by
  intro B _ _ E hE
  have hint : interior (E : Set B) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨r, hr, hball⟩ := hx
    have hxE : x ∈ E := hball (Metric.mem_ball_self hr)
    apply hE
    rw [eq_top_iff]
    intro v _
    set t : ℝ := r / (2 * (‖v‖ + 1))
    have ht_pos : 0 < t := div_pos hr (by positivity)
    have hnorm : ‖t • v‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hdenom : 0 < 2 * (‖v‖ + 1) := by positivity
      have h1 : t * ‖v‖ = r * (‖v‖ / (2 * (‖v‖ + 1))) := by
        simp only [t]; ring
      rw [h1]
      have hlt : ‖v‖ / (2 * (‖v‖ + 1)) < 1 := by
        rw [div_lt_one hdenom]
        linarith [norm_nonneg v]
      nlinarith
    have hmem : x + t • v ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hnorm
    have hsum : x + t • v ∈ E := hball hmem
    have htv : t • v ∈ E := by
      have hsub := E.sub_mem hsum hxE
      simpa using hsub
    have hv : t⁻¹ • (t • v) ∈ E := E.smul_mem t⁻¹ htv
    rwa [inv_smul_smul₀ ht_pos.ne'] at hv
  refine ⟨hint, fun hcl => ?_⟩
  rw [IsNowhereDense, hcl.closure_eq, hint]
