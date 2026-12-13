import OMAStatements.S_mo_114743
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_114743.main := by
  intro V _ _ σ hσ_addL hσ_smulL hσ_skew A _ _ _ W hW0 hWnorm hWeyl
  have hσ_self : ∀ u : V, σ u u = 0 := by
    intro u
    have h := hσ_skew u u
    linarith
  have hσ_negL : ∀ u v : V, σ (-u) v = -σ u v := by
    intro u v
    have h := hσ_smulL (-1) u v
    simpa using h
  have hσ_negR : ∀ u v : V, σ u (-v) = -σ u v := by
    intro u v
    rw [hσ_skew, hσ_negL, hσ_skew, neg_neg]
  have hσ_smulR : ∀ (t : ℝ) (u v : V), σ u (t • v) = t * σ u v := by
    intro t u v
    rw [hσ_skew, hσ_smulL, hσ_skew]
    ring
  have hWinv : ∀ v : V, W v * W (-v) = 1 := by
    intro v
    rw [hWeyl, add_neg_cancel, hW0, hσ_negR, hσ_self, neg_zero]
    simp
  have hsep : ∀ f g : V, (∃ h : V, σ (f - g) h ≠ 0) → 1 ≤ ‖W f - W g‖ ∧ ‖W f - W g‖ ≤ 2 := by
    intro f g ⟨h, hh⟩
    constructor
    · let u : V := f - g
      let t : ℝ := Real.pi / (2 * σ u h)
      have h2t : 2 * t * σ u h = Real.pi := by
        dsimp only [t, u]
        field_simp [hh]
      have hconj : W (t • h) * W u * W (-(t • h)) = -W u := by
        rw [hWeyl (t • h) u, smul_mul_assoc, hWeyl (t • h + u) (-(t • h)), smul_smul]
        have hadd : t • h + u + -(t • h) = u := by abel
        rw [hadd]
        have hσ1 : σ (t • h) u = -t * σ u h := by
          rw [hσ_smulL, hσ_skew]
          ring
        have hσ2 : σ (t • h + u) (-(t • h)) = -t * σ u h := by
          rw [hσ_addL, hσ_negR, hσ_self, neg_zero, zero_add, hσ_negR, hσ_smulR]
          ring
        rw [hσ1, hσ2, ← Complex.exp_add]
        have hexp :
            -Complex.I * ((-t * σ u h : ℝ) : ℂ) + -Complex.I * ((-t * σ u h : ℝ) : ℂ) =
              (Real.pi : ℂ) * Complex.I := by
          rw [← h2t]
          push_cast
          ring
        rw [hexp, Complex.exp_pi_mul_I, neg_one_smul]
      let c : ℂ := Complex.exp (-Complex.I * (σ f (-g) : ℂ))
      let X : A := c • W u - 1
      have hXeq : (W f - W g) * W (-g) = X := by
        rw [sub_mul, hWinv g, hWeyl f (-g), ← sub_eq_add_neg]
      have hXconj : W (t • h) * X * W (-(t • h)) = -(c • W u) - 1 := by
        dsimp only [X]
        rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hconj, mul_one, hWinv, smul_neg]
      have hsum : X + W (t • h) * X * W (-(t • h)) = (-2 : ℂ) • (1 : A) := by
        rw [hXconj]
        dsimp only [X]
        have h2 : (-2 : ℂ) • (1 : A) = -(1 : A) - 1 := by
          have : (-2 : ℂ) = -1 + -1 := by norm_num
          rw [this, add_smul, neg_one_smul, sub_eq_add_neg]
        rw [h2]
        abel
      have h2le : (2 : ℝ) ≤ 2 * ‖X‖ := by
        have hnorm2 : ‖(-2 : ℂ) • (1 : A)‖ = 2 := by
          rw [norm_smul, norm_one, mul_one]
          norm_num
        have htri : ‖(-2 : ℂ) • (1 : A)‖ ≤ ‖X‖ + ‖W (t • h) * X * W (-(t • h))‖ := by
          rw [← hsum]
          exact norm_add_le _ _
        have hmul : ‖W (t • h) * X * W (-(t • h))‖ ≤ ‖X‖ := by
          calc ‖W (t • h) * X * W (-(t • h))‖
              ≤ ‖W (t • h) * X‖ * ‖W (-(t • h))‖ := norm_mul_le _ _
            _ ≤ (‖W (t • h)‖ * ‖X‖) * ‖W (-(t • h))‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ = ‖X‖ := by rw [hWnorm, hWnorm, one_mul, mul_one]
        linarith
      have hXle : ‖X‖ ≤ ‖W f - W g‖ := by
        rw [← hXeq]
        calc ‖(W f - W g) * W (-g)‖
            ≤ ‖W f - W g‖ * ‖W (-g)‖ := norm_mul_le _ _
          _ = ‖W f - W g‖ := by rw [hWnorm, mul_one]
      linarith
    · calc ‖W f - W g‖
          ≤ ‖W f‖ + ‖W g‖ := norm_sub_le _ _
        _ = 2 := by rw [hWnorm, hWnorm]; norm_num
  refine ⟨hsep, ?_⟩
  intro α f hα0 hnondeg hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (1 / 2) (by norm_num)
  obtain ⟨a, ha_lt, h, hh⟩ := hnondeg δ hδ_pos
  have hdist : dist a 0 < δ := by
    simpa [Real.dist_eq] using ha_lt
  have hclose := hδ hdist
  rw [hα0, dist_eq_norm] at hclose
  have hge := (hsep (α a f) f ⟨h, hh⟩).1
  linarith
