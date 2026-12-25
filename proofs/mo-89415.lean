import OMAStatements.S_mo_89415
import Mathlib

namespace OMA.P_mo_89415

open OMA.S_mo_89415

end OMA.P_mo_89415

open OMA.P_mo_89415 OMA.S_mo_89415 in
theorem OMA.solution : type_of% @OMA.S_mo_89415.main := by
  intro R C X Y _ _ p q r f u
  refine ⟨?_, ⟨Real.sqrt_nonneg _, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro hR
    have hneg : 0 < -R := by linarith
    refine ⟨Real.sqrt (-R), ⟨Real.sqrt_pos.mpr hneg, ?_⟩, ?_⟩
    · rw [Real.sq_sqrt (le_of_lt hneg)]
      field_simp [ne_of_lt hR]
    · rintro lam ⟨hlam, heq⟩
      have hsq : lam ^ 2 = -R := by
        have hne : lam ^ 2 ≠ 0 := by positivity
        field_simp [hne] at heq; linarith
      have : Real.sqrt (lam ^ 2) = Real.sqrt (-R) := congr_arg Real.sqrt hsq
      rwa [Real.sqrt_sq (le_of_lt hlam)] at this
  · unfold prodDist
    rw [dist_comm q.1 p.1, show (q.2 - p.2) ^ 2 = (p.2 - q.2) ^ 2 by ring]
  · unfold prodDist
    rw [Real.sqrt_eq_zero (by positivity)]
    constructor
    · intro h
      have h1 : dist p.1 q.1 = 0 := by nlinarith [dist_nonneg (x := p.1) (y := q.1), sq_nonneg (p.2 - q.2)]
      have h2 : p.2 - q.2 = 0 := by nlinarith [sq_nonneg (dist p.1 q.1), sq_nonneg (p.2 - q.2)]
      exact Prod.ext (dist_eq_zero.mp h1) (by linarith)
    · rintro rfl; simp
  · unfold prodDist
    have htri1 : dist p.1 r.1 ≤ dist p.1 q.1 + dist q.1 r.1 := dist_triangle p.1 q.1 r.1
    have htri2 : |p.2 - r.2| ≤ |p.2 - q.2| + |q.2 - r.2| := by
      have := abs_add_le (p.2 - q.2) (q.2 - r.2)
      simpa [show p.2 - q.2 + (q.2 - r.2) = p.2 - r.2 by ring] using this
    set a1 := dist p.1 q.1
    set b1 := |p.2 - q.2|
    set a2 := dist q.1 r.1
    set b2 := |q.2 - r.2|
    have ha1 : 0 ≤ a1 := dist_nonneg
    have ha2 : 0 ≤ a2 := dist_nonneg
    have hb1 : 0 ≤ b1 := abs_nonneg _
    have hb2 : 0 ≤ b2 := abs_nonneg _
    have hsq1 : (p.2 - q.2) ^ 2 = b1 ^ 2 := (sq_abs _).symm
    have hsq2 : (q.2 - r.2) ^ 2 = b2 ^ 2 := (sq_abs _).symm
    have hsq3 : (p.2 - r.2) ^ 2 = |p.2 - r.2| ^ 2 := (sq_abs _).symm
    have hcs : a1 * a2 + b1 * b2 ≤ Real.sqrt (a1 ^ 2 + b1 ^ 2) * Real.sqrt (a2 ^ 2 + b2 ^ 2) := by
      have hnonneg : 0 ≤ Real.sqrt (a1 ^ 2 + b1 ^ 2) * Real.sqrt (a2 ^ 2 + b2 ^ 2) := by positivity
      have hsq : (a1 * a2 + b1 * b2) ^ 2 ≤ (Real.sqrt (a1 ^ 2 + b1 ^ 2) * Real.sqrt (a2 ^ 2 + b2 ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
      nlinarith
    have hrhs_sq : (dist p.1 r.1 ^ 2 + (p.2 - r.2) ^ 2) ≤
        (Real.sqrt (a1 ^ 2 + b1 ^ 2) + Real.sqrt (a2 ^ 2 + b2 ^ 2)) ^ 2 := by
      rw [hsq3]
      have hd_sq : dist p.1 r.1 ^ 2 ≤ (a1 + a2) ^ 2 := by nlinarith [dist_nonneg (x := p.1) (y := r.1)]
      have ht_sq : |p.2 - r.2| ^ 2 ≤ (b1 + b2) ^ 2 := by nlinarith [abs_nonneg (p.2 - r.2)]
      calc dist p.1 r.1 ^ 2 + |p.2 - r.2| ^ 2
          ≤ (a1 + a2) ^ 2 + (b1 + b2) ^ 2 := by linarith
        _ = (a1 ^ 2 + b1 ^ 2) + (a2 ^ 2 + b2 ^ 2) + 2 * (a1 * a2 + b1 * b2) := by ring
        _ ≤ (a1 ^ 2 + b1 ^ 2) + (a2 ^ 2 + b2 ^ 2) +
            2 * (Real.sqrt (a1 ^ 2 + b1 ^ 2) * Real.sqrt (a2 ^ 2 + b2 ^ 2)) := by linarith
        _ = (Real.sqrt (a1 ^ 2 + b1 ^ 2) + Real.sqrt (a2 ^ 2 + b2 ^ 2)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    rw [hsq1, hsq2]
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hrhs_sq⟩
  · intro hC hlip hca
    rw [Metric.cauchySeq_iff] at hca ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hca (ε / C) (div_pos hε hC)
    refine ⟨N, fun m hm n hn => ?_⟩
    calc dist (f (u m)) (f (u n)) ≤ C * dist (u m) (u n) := hlip _ _
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN m hm n hn) hC
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)
  · have htend : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨htend.cauchySeq, ?_⟩
    rintro ⟨t, ht0, ht⟩
    have heq : t = 0 := tendsto_nhds_unique ht htend
    linarith
