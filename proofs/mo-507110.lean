import OMAStatements.S_mo_507110
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_507110.main := by
  constructor
  · intro M hM
    have hint : ∀ R : ℝ, 0 ≤ R →
        ∫ s in (0 : ℝ)..R, (1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3) = R / (R + M) ^ 2 := by
      intro R hR
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun x => x / (x + M) ^ 2) (1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3) s := by
        intro s hs
        rw [Set.uIcc_of_le hR] at hs
        have hsM : s + M ≠ 0 := by linarith [hs.1]
        have hden : HasDerivAt (fun x => (x + M) ^ 2) (2 * (s + M)) s := by
          have h1 : HasDerivAt (fun x => x + M) 1 s := (hasDerivAt_id s).add_const M
          have h2 : HasDerivAt (fun x => (x + M) ^ 2) ((2 : ℕ) * (s + M) ^ (2 - 1) * 1) s :=
            h1.pow 2
          exact h2.congr_deriv (by ring)
        have hq := (hasDerivAt_id s).div hden (pow_ne_zero 2 hsM)
        refine hq.congr_deriv ?_
        dsimp only [id_eq]
        field_simp [hsM]
      have hcont : ContinuousOn (fun s : ℝ => 1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3)
          (Set.uIcc (0 : ℝ) R) := by
        rw [Set.uIcc_of_le hR]
        refine ContinuousOn.sub ?_ ?_
        · refine continuousOn_const.div ?_ (fun s hs => pow_ne_zero 2 (by linarith [hs.1]))
          exact (continuousOn_id.add continuousOn_const).pow 2
        · refine (continuousOn_const.mul continuousOn_id).div ?_
            (fun s hs => pow_ne_zero 3 (by linarith [hs.1]))
          exact (continuousOn_id.add continuousOn_const).pow 3
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable)
      simpa using hftc
    refine ⟨hint, ?_⟩
    have htend : Filter.Tendsto (fun R : ℝ => R / (R + M) ^ 2) Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun R : ℝ => R⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero
      refine squeeze_zero_norm' ?_ hinv
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      have hRM : 0 < R + M := by linarith
      rw [Real.norm_of_nonneg (div_nonneg hR.le (sq_nonneg _)), inv_eq_one_div]
      rw [div_le_div_iff₀ (pow_pos hRM 2) hR]
      nlinarith
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    exact (hint R hR).symm
  · intro X b c hX h1 h2
    have h3 : (X + c) ^ 2 - b ^ 2 ≠ 0 := by
      have hfac : (X + c) ^ 2 - b ^ 2 = (X + b + c) * (X - b + c) := by ring
      rw [hfac]
      exact mul_ne_zero h1 h2
    field_simp [hX, h1, h2, h3]
    ring
