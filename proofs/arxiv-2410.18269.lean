import OMAStatements.S_arxiv_2410_18269
import Mathlib

/-!
Both parts compare `v^(-γ) - u^(-γ)` with `n^β (u - v)`. By the mean value theorem
`v^(-γ) - u^(-γ) = γ ξ^(-γ-1) (u - v)` for some `ξ ∈ [v, u]`.
(b) `ξ ≥ 2/n ≥ 1/n` gives `ξ^(-γ-1) ≤ n^(γ+1)`, so `c₀ = γ` works.
(a) `ξ ≤ 2 log n / n` gives `γ ξ^(-γ-1) ≥ γ n^(γ+1) / (2 log n)^(γ+1) ≥ n^α` for large `n`,
because `(log n)^(γ+1) = o(n^(γ+1-α))`.
-/

open OMA.S_arxiv_2410_18269 Filter

theorem arxiv241018269_mvt (γ u v : ℝ) (hv : 0 < v) (hvu : v ≤ u) :
    ∃ ξ, v ≤ ξ ∧ ξ ≤ u ∧ v ^ (-γ) - u ^ (-γ) = γ * ξ ^ (-γ - 1) * (u - v) := by
  rcases hvu.eq_or_lt with h | h
  · subst h
    exact ⟨v, le_rfl, le_rfl, by ring⟩
  · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-γ))
      (fun x => -γ * x ^ (-γ - 1)) h
      (fun x hx => (Real.continuousAt_rpow_const x (-γ)
        (Or.inl (ne_of_gt (lt_of_lt_of_le hv hx.1)))).continuousWithinAt)
      (fun x hx => Real.hasDerivAt_rpow_const (p := -γ) (Or.inl (ne_of_gt (hv.trans hx.1))))
    refine ⟨c, hc.1.le, hc.2.le, ?_⟩
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at hd
    linear_combination hd

theorem arxiv241018269_b : ∀ γ : ℝ, 0 < γ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ u v : ℝ, 2 / (n : ℝ) ≤ v → v ≤ u → u ≤ 1 →
        0 ≤ (cRun n (γ + 1) u / cRun n (γ + 1) v) ^ c₀ ∧
        (cRun n (γ + 1) u / cRun n (γ + 1) v) ^ c₀ ≤ cFix γ u / cFix γ v ∧
        cFix γ u / cFix γ v ≤ 1 := by
  intro γ hγ
  refine ⟨γ, hγ, ?_⟩
  intro n hn u v hv hvu _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  unfold cRun cFix
  rw [← Real.exp_sub, ← Real.exp_sub, ← Real.exp_mul]
  refine ⟨by positivity, ?_, ?_⟩
  · apply Real.exp_le_exp.mpr
    obtain ⟨ξ, hξ1, hξ2, hξ⟩ := arxiv241018269_mvt γ u v hv0 hvu
    have hb1 : ξ ^ (-γ - 1) ≤ (1 / (n : ℝ)) ^ (-γ - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        ((div_le_div_of_nonneg_right (by norm_num) hn'.le).trans (hv.trans hξ1)) (by linarith)
    have hb2 : (1 / (n : ℝ)) ^ (-γ - 1) = (n : ℝ) ^ (γ + 1) := by
      rw [show -γ - 1 = -(γ + 1) by ring, one_div, Real.inv_rpow hn'.le, Real.rpow_neg hn'.le,
        inv_inv]
    rw [hb2] at hb1
    have := mul_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr hvu)) (sub_nonneg.mpr hb1)
    nlinarith
  · apply Real.exp_le_one_iff.mpr
    have := Real.rpow_le_rpow_of_nonpos hv0 hvu (show -γ ≤ 0 by linarith)
    linarith

theorem arxiv241018269_a : ∀ γ α : ℝ, 0 < α - 1 → α - 1 < γ →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ u v : ℝ, 0 < v → v ≤ u → u ≤ 2 * Real.log n / n →
        0 ≤ cFix γ u / cFix γ v ∧
        cFix γ u / cFix γ v ≤ cRun n α u / cRun n α v ∧
        cRun n α u / cRun n α v ≤ 1 := by
  intro γ α h1 h2
  have hγ : 0 < γ := by linarith
  have hlo := isLittleO_log_rpow_rpow_atTop (γ + 1) (show 0 < γ + 1 - α by linarith)
  have hev := hlo.bound (show 0 < γ / 2 ^ (γ + 1) by positivity)
  have hev2 := tendsto_natCast_atTop_atTop.eventually (hev.and (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev2
  refine ⟨N, fun n hnN u v hv hvu hu => ?_⟩
  obtain ⟨hb, hx2⟩ := hN n hnN
  set x : ℝ := (n : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hb
  unfold cRun cFix
  rw [← Real.exp_sub, ← Real.exp_sub]
  refine ⟨by positivity, ?_, ?_⟩
  · apply Real.exp_le_exp.mpr
    obtain ⟨ξ, hξ1, hξ2, hξ⟩ := arxiv241018269_mvt γ u v hv hvu
    have hξ0 : 0 < ξ := lt_of_lt_of_le hv hξ1
    set L : ℝ := 2 * Real.log x / x with hL
    have hL0 : 0 < L := by positivity
    have hc1 : L ^ (-γ - 1) ≤ ξ ^ (-γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hξ0 (hξ2.trans hu) (by linarith)
    set P : ℝ := 2 ^ (γ + 1) * Real.log x ^ (γ + 1) with hP
    set Q : ℝ := x ^ (γ + 1 - α) with hQ
    set A : ℝ := x ^ α with hA
    have hP0 : 0 < P := by positivity
    have hA0 : 0 < A := by positivity
    have hPQ : P ≤ γ * Q := by
      have := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 ^ (γ + 1) by positivity)
      calc P ≤ 2 ^ (γ + 1) * (γ / 2 ^ (γ + 1) * Q) := this
        _ = γ * Q := by field_simp
    have hLpow : L ^ (-γ - 1) = A * Q / P := by
      rw [show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg hL0.le, hL,
        Real.div_rpow (by positivity) hx0.le, Real.mul_rpow (by norm_num) hlog.le, hA, hQ,
        ← Real.rpow_add hx0, show α + (γ + 1 - α) = γ + 1 by ring, inv_div]
    have hkey : A ≤ γ * ξ ^ (-γ - 1) := by
      have h3 : A ≤ γ * (A * Q / P) := by
        rw [mul_div_assoc', le_div_iff₀ hP0]
        nlinarith [mul_le_mul_of_nonneg_left hPQ hA0.le]
      rw [hLpow] at hc1
      nlinarith
    have := mul_nonneg (sub_nonneg.mpr hkey) (sub_nonneg.mpr hvu)
    nlinarith
  · apply Real.exp_le_one_iff.mpr
    have : 0 ≤ x ^ α := by positivity
    nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18269.main :=
  ⟨arxiv241018269_a, arxiv241018269_b⟩
