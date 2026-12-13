import OMAStatements.S_mo_442863
import Mathlib.MeasureTheory.Integral.IntegrableOn

open MeasureTheory Filter Topology

private theorem lim_int {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (f : ℕ → X → ℝ) (g : X → ℝ) (hf : ∀ k, Continuous (f k))
    (hb : ∀ k, ∃ C, ∀ x, ‖f k x‖ ≤ C) (hu : TendstoUniformly f g atTop) :
    Tendsto (fun k => ∫ x, f k x ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hg : Continuous g := hu.continuous (Frequently.of_forall hf)
  have hint : ∀ k, Integrable (f k) ν := fun k => by
    obtain ⟨C, hC⟩ := hb k
    exact Integrable.of_bound (hf k).aestronglyMeasurable C (ae_of_all _ hC)
  have hgi : Integrable g ν := by
    obtain ⟨k, hk⟩ := (Metric.tendstoUniformly_iff.mp hu 1 one_pos).exists
    obtain ⟨C, hC⟩ := hb k
    refine Integrable.of_bound hg.aestronglyMeasurable (C + 1) (ae_of_all _ fun x => ?_)
    have h1 := hk x
    rw [Real.dist_eq] at h1
    have h2 := hC x
    rw [Real.norm_eq_abs] at h2 ⊢
    have := abs_sub_abs_le_abs_sub (g x) (f k x)
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hm : 0 < ν.real Set.univ + 1 := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hu (ε / (ν.real Set.univ + 1))
    (by positivity)).exists_forall_of_atTop
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, ← integral_sub (hint k) hgi]
  have hle : ‖∫ x, (f k x - g x) ∂ν‖ ≤ ε / (ν.real Set.univ + 1) * ν.real Set.univ := by
    apply norm_integral_le_of_norm_le_const
    refine ae_of_all _ fun x => ?_
    have := hN k hk x
    rw [Real.dist_eq, abs_sub_comm] at this
    rw [Real.norm_eq_abs]
    exact this.le
  rw [← Real.norm_eq_abs]
  calc ‖∫ x, (f k x - g x) ∂ν‖ ≤ ε / (ν.real Set.univ + 1) * ν.real Set.univ := hle
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hm]
      have : 0 ≤ ν.real Set.univ := by positivity
      nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_442863.main := by
  intro n μ ν₁ ν₂ h1 h2 hdiv πs π hC hK hu
  have hc : ∀ k, Continuous (πs k) := fun k => (hC k).continuous
  have hb : ∀ k, ∃ C, ∀ x, ‖πs k x‖ ≤ C := fun k =>
    (hc k).bounded_above_of_compact_support (hK k)
  have e : (fun k => ∑ j, ∫ x, fderiv ℝ (πs k) x (Pi.single j 1) ∂(μ j)) =
      fun k => ∫ x, πs k x ∂ν₁ - ∫ x, πs k x ∂ν₂ := by
    funext k
    exact hdiv (πs k) (hC k) (hK k)
  rw [e]
  exact (lim_int ν₁ πs π hc hb hu).sub (lim_int ν₂ πs π hc hb hu)
