import OMAStatements.S_mo_257494
import Mathlib

open OMA.S_mo_257494 in
theorem OMA.solution : type_of% @OMA.S_mo_257494.main := by
  have hneg : ∀ x : ℝ, x < 0 → F x = 0 := fun x hx => by
    unfold F
    have hsimp : (fun v : ℝ => if 0 ≤ v + x - v then max (v - 1 / 4 - x) 0 else 0) = fun _ => 0 := by
      ext v
      have hnegx : ¬ 0 ≤ x := by linarith
      have : ¬ 0 ≤ v + x - v := by linarith
      rw [if_neg this]
    rw [hsimp, intervalIntegral.integral_zero]
  have hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → F x = (3 / 4 - x) ^ 2 / 2 := fun x hx0 hx1 => by
    unfold F
    set c : ℝ := 1 / 4 + x
    have hc0 : 0 ≤ c := by dsimp only [c]; linarith
    have hc1 : c ≤ 1 := by dsimp only [c]; linarith
    have hsimp : (fun v : ℝ => if 0 ≤ v + x - v then max (v - 1 / 4 - x) 0 else 0) =
        fun v : ℝ => max (v - c) 0 := by
      ext v
      have : 0 ≤ v + x - v := by linarith
      simp only [if_pos this, c]
      congr 1; ring
    rw [hsimp]
    have hcont : Continuous (fun v : ℝ => max (v - c) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c 1)]
    have hleft : ∫ v in (0 : ℝ)..c, max (v - c) 0 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => by
        rw [Set.uIcc_of_le hc0] at hv
        exact max_eq_right (by linarith [hv.2])]
      exact intervalIntegral.integral_zero
    have hright : ∫ v in c..1, max (v - c) 0 = (1 - c) ^ 2 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun v => v - c) fun v hv => by
        rw [Set.uIcc_of_le hc1] at hv
        exact max_eq_left (by linarith [hv.1])]
      have hderiv : ∀ v ∈ Set.uIcc c 1, HasDerivAt (fun t : ℝ => (t - c) ^ 2 / 2) (v - c) v := by
        intro v _
        have h1 := ((hasDerivAt_id v).sub_const c).pow 2
        refine (h1.div_const 2).congr_deriv ?_; simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.sub continuous_const).intervalIntegrable c 1)]
      ring
    rw [hleft, hright, zero_add]
    dsimp only [c]; ring
  refine ⟨hneg, hpos, ?_⟩
  intro hcont
  have hF0 : F 0 = 9 / 32 := by rw [hpos 0 (by norm_num) (by norm_num)]; norm_num
  have htend : Filter.Tendsto (fun n : ℕ => -((n + 1 : ℝ)⁻¹)) Filter.atTop (nhds (0 : ℝ)) := by
    have := tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa using this.neg
  have hFtend : Filter.Tendsto (fun n : ℕ => F (-((n + 1 : ℝ)⁻¹))) Filter.atTop (nhds (F 0)) :=
    hcont.tendsto.comp htend
  have hconst : (fun n : ℕ => F (-((n + 1 : ℝ)⁻¹))) = fun _ => 0 := by
    ext n
    exact hneg _ (by
      have hp : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith)
  rw [hconst] at hFtend
  have hzero : F 0 = 0 := tendsto_nhds_unique hFtend tendsto_const_nhds
  linarith
