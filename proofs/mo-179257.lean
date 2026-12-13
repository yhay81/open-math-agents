import OMAStatements.S_mo_179257
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Basic

open OMA.S_mo_179257

theorem OMA.solution : type_of% @OMA.S_mo_179257.main := by
  intro A _ 𝒰
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [nullSeqIdeal]
  · intro f hf g hg
    refine squeeze_zero (fun n => norm_nonneg _)
      (fun n => norm_add_le (f n) (g n)) ?_
    simpa using hf.add hg
  · intro f hf
    simpa [nullSeqIdeal, norm_neg] using hf
  · intro g f hf
    constructor
    · refine squeeze_zero (fun n => norm_nonneg _)
        (fun n => (norm_mul_le (g n) (f n)).trans
          (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm n) (norm_nonneg (f n)))) ?_
      simpa using hf.const_mul ‖g‖
    · refine squeeze_zero (fun n => norm_nonneg _)
        (fun n => (norm_mul_le (f n) (g n)).trans
          (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm n) (norm_nonneg (f n)))) ?_
      simpa using hf.mul_const ‖g‖
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro f hf
    have hnot : ¬ Filter.Tendsto (fun n : ℕ => ‖f n‖) (𝒰 : Filter ℕ) (nhds 0) := hf
    rw [Metric.tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hnot_ev⟩ := hnot
    refine ⟨ε / 2, by linarith, fun g hg => ?_⟩
    intro hgI
    change Filter.Tendsto (fun n : ℕ => ‖g n‖) (𝒰 : Filter ℕ) (nhds 0) at hgI
    rw [Metric.tendsto_nhds] at hgI
    have hgev : ∀ᶠ n : ℕ in (𝒰 : Filter ℕ), dist ‖g n‖ 0 < ε / 2 := hgI (ε / 2) (by linarith)
    obtain ⟨n, hnf, hng⟩ := (hnot_ev.and hgev).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnf hng
    have hdist : ‖f n - g n‖ < ε / 2 := by
      calc
        ‖f n - g n‖ = ‖(f - g) n‖ := rfl
        _ ≤ ‖f - g‖ := (f - g).norm_coe_le_norm n
        _ = dist g f := by rw [dist_comm, dist_eq_norm]
        _ < ε / 2 := hg
    have htri : ‖f n‖ ≤ ‖f n - g n‖ + ‖g n‖ := by
      have : f n = (f n - g n) + g n := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith
