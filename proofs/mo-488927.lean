import OMAStatements.S_mo_488927
import Mathlib.Tactic.Linarith

private lemma dist_seg_left (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    dist (c₁ + (r₁ / (r₁ + r₂)) • (c₂ - c₁)) c₁ = (r₁ / (r₁ + r₂)) * dist c₁ c₂ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
    ← dist_eq_norm, dist_comm]

private lemma dist_seg_right (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    dist (c₁ + (r₁ / (r₁ + r₂)) • (c₂ - c₁)) c₂ = (r₂ / (r₁ + r₂)) * dist c₁ c₂ := by
  have hr12 : r₁ + r₂ ≠ 0 := by linarith
  have hsub : c₁ + (r₁ / (r₁ + r₂)) • (c₂ - c₁) - c₂ = (-(r₂ / (r₁ + r₂))) • (c₂ - c₁) := by
    have hcoeff : r₁ / (r₁ + r₂) - 1 = -(r₂ / (r₁ + r₂)) := by
      field_simp [hr12]
      ring
    calc
      c₁ + (r₁ / (r₁ + r₂)) • (c₂ - c₁) - c₂
          = (r₁ / (r₁ + r₂)) • (c₂ - c₁) - (1 : ℝ) • (c₂ - c₁) := by
            rw [one_smul]; abel
      _ = (r₁ / (r₁ + r₂) - 1) • (c₂ - c₁) := (sub_smul _ _ _).symm
      _ = (-(r₂ / (r₁ + r₂))) • (c₂ - c₁) := by rw [hcoeff]
  rw [dist_eq_norm, hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity),
    ← dist_eq_norm, dist_comm]

theorem OMA.solution : type_of% @OMA.S_mo_488927.main := by
  intro c₁ c₂ r₁ r₂ hr₁ hr₂
  have hr12 : 0 < r₁ + r₂ := by linarith
  have h1 : Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂) ↔ r₁ + r₂ ≤ dist c₁ c₂ := by
    constructor
    · intro hdisj
      by_contra hlt
      push Not at hlt
      let x := c₁ + (r₁ / (r₁ + r₂)) • (c₂ - c₁)
      have hx1 : x ∈ Metric.ball c₁ r₁ := by
        rw [Metric.mem_ball, dist_seg_left c₁ c₂ hr₁ hr₂]
        have : r₁ / (r₁ + r₂) * dist c₁ c₂ < r₁ / (r₁ + r₂) * (r₁ + r₂) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
        rwa [div_mul_cancel₀ _ hr12.ne'] at this
      have hx2 : x ∈ Metric.ball c₂ r₂ := by
        rw [Metric.mem_ball, dist_seg_right c₁ c₂ hr₁ hr₂]
        have : r₂ / (r₁ + r₂) * dist c₁ c₂ < r₂ / (r₁ + r₂) * (r₁ + r₂) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
        rwa [div_mul_cancel₀ _ hr12.ne'] at this
      exact Set.disjoint_left.mp hdisj hx1 hx2
    · intro hle
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [Metric.mem_ball] at hx1 hx2
      have htri : dist c₁ c₂ ≤ dist c₁ x + dist x c₂ := dist_triangle c₁ x c₂
      rw [dist_comm c₁ x] at htri
      linarith
  have h2 : (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty ↔
      dist c₁ c₂ ≤ r₁ + r₂ := by
    constructor
    · rintro ⟨x, hx1, hx2⟩
      rw [Metric.mem_closedBall] at hx1 hx2
      have htri : dist c₁ c₂ ≤ dist c₁ x + dist x c₂ := dist_triangle c₁ x c₂
      rw [dist_comm c₁ x] at htri
      linarith
    · intro hle
      refine ⟨c₁ + (r₁ / (r₁ + r₂)) • (c₂ - c₁), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_seg_left c₁ c₂ hr₁ hr₂]
        have : r₁ / (r₁ + r₂) * dist c₁ c₂ ≤ r₁ / (r₁ + r₂) * (r₁ + r₂) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        rwa [div_mul_cancel₀ _ hr12.ne'] at this
      · rw [Metric.mem_closedBall, dist_seg_right c₁ c₂ hr₁ hr₂]
        have : r₂ / (r₁ + r₂) * dist c₁ c₂ ≤ r₂ / (r₁ + r₂) * (r₁ + r₂) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        rwa [div_mul_cancel₀ _ hr12.ne'] at this
  refine ⟨h1, h2, fun hdisj => ?_⟩
  rw [h2]
  have hge : r₁ + r₂ ≤ dist c₁ c₂ := h1.mp hdisj
  exact ⟨fun hle => le_antisymm hle hge, fun heq => heq.le⟩
