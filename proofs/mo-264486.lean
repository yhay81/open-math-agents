import OMAStatements.S_mo_264486
import Mathlib.Tactic.Linarith

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_264486.main := by
  intro X _
  refine ⟨?_, ?_, ?_⟩
  · intro f _ hsupp
    have hev : f =ᶠ[cocompact X] 0 := by
      have hmem : (tsupport f)ᶜ ∈ cocompact X := hsupp.compl_mem_cocompact
      filter_upwards [hmem] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    exact tendsto_const_nhds.congr' hev.symm
  · intro f hcont h0
    have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
    have hpre : f ⁻¹' Metric.ball (0 : ℝ) 1 ∈ cocompact X := h0 hball
    rw [mem_cocompact] at hpre
    rcases hpre with ⟨K, hK, hKsub⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 1, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have hfx : |f x| ≤ C := by simpa [Real.norm_eq_abs] using hC x hx
      exact hfx.trans (le_max_left C 1)
    · have hlt : dist (f x) 0 < 1 := hKsub hx
      rw [Real.dist_eq, sub_zero] at hlt
      exact hlt.le.trans (le_max_right C 1)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact tendsto_const_nhds
    · intro f hf g hg
      have h := hf.add hg
      simpa [BoundedContinuousFunction.coe_add, Pi.add_def] using h
    · intro f hf g hg
      have h := hf.mul hg
      simpa [BoundedContinuousFunction.coe_mul, Pi.mul_def] using h
    · intro c f hf
      simpa [BoundedContinuousFunction.coe_smul] using hf.const_smul c
    · rw [← isSeqClosed_iff_isClosed]
      intro u f hu hlim
      change Tendsto f (cocompact X) (𝓝 0)
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨N, hN⟩ := hlim (ε / 2) (by linarith)
      have hdist : dist (u N) f < ε / 2 := hN N le_rfl
      have hg : ∀ᶠ x in cocompact X, dist (u N x) 0 < ε / 2 :=
        Metric.tendsto_nhds.1 (hu N) (ε / 2) (by linarith)
      filter_upwards [hg] with x hx
      have hpt : dist (u N x) (f x) ≤ dist (u N) f :=
        BoundedContinuousFunction.dist_coe_le_dist x
      calc
        dist (f x) 0 ≤ dist (f x) (u N x) + dist (u N x) 0 := dist_triangle _ _ _
        _ = dist (u N x) (f x) + dist (u N x) 0 := by rw [dist_comm]
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := by ring
