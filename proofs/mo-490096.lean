import OMAStatements.S_mo_490096
import Mathlib

open OMA.S_mo_490096 Filter Topology

section Helpers

private lemma hatAdd_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Set (E × E)) : hatAdd A B = hatAdd B A := by
  have hsub : ∀ (X Y : Set (E × E)), hatAdd X Y ⊆ hatAdd Y X := by
    rintro X Y ⟨x, p⟩ ⟨xn, yn, pn, qn, hX, hY, hxt, hyt, hpq, hnorm⟩
    refine ⟨yn, xn, qn, pn, hY, hX, hyt, hxt, ?_, ?_⟩
    · simpa [add_comm] using hpq
    · have hxy : Tendsto (fun n => ‖yn n - xn n‖) atTop (nhds 0) := by
        have hsub0 : Tendsto (fun n => yn n - xn n) atTop (nhds (x - x)) := hyt.sub hxt
        simpa [sub_self] using hsub0.norm
      have hbound : ∀ n, ‖yn n - xn n‖ * ‖qn n‖ ≤
          ‖yn n - xn n‖ * ‖pn n + qn n‖ + ‖xn n - yn n‖ * ‖pn n‖ := by
        intro n
        have hq : ‖qn n‖ ≤ ‖pn n + qn n‖ + ‖pn n‖ := by
          have := norm_sub_le (pn n + qn n) (pn n)
          simpa [add_sub_cancel_left] using this
        have hmul := mul_le_mul_of_nonneg_left hq (norm_nonneg (yn n - xn n))
        rw [mul_add, norm_sub_rev (yn n) (xn n)] at hmul
        simpa [norm_sub_rev] using hmul
      have hrhs : Tendsto (fun n => ‖yn n - xn n‖ * ‖pn n + qn n‖ + ‖xn n - yn n‖ * ‖pn n‖)
          atTop (nhds 0) := by
        have h1 : Tendsto (fun n => ‖yn n - xn n‖ * ‖pn n + qn n‖) atTop (nhds (0 * ‖p‖)) :=
          hxy.mul hpq.norm
        simpa using h1.add hnorm
      exact squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbound hrhs
  exact Set.Subset.antisymm (hsub A B) (hsub B A)

private lemma fiberAdd_subset_hatAdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Set (E × E)) : fiberAdd A B ⊆ hatAdd A B := by
  rintro ⟨x, r⟩ ⟨p, q, hp, hq, hadd⟩
  refine ⟨fun _ => x, fun _ => x, fun _ => p, fun _ => q,
    fun _ => hp, fun _ => hq, tendsto_const_nhds, tendsto_const_nhds, ?_, ?_⟩
  · simpa [hadd] using (tendsto_const_nhds (x := p + q))
  · simp

private lemma hatAdd_isConic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set (E × E)} (hA : IsConic A) (hB : IsConic B) : IsConic (hatAdd A B) := by
  rintro x p c ⟨xn, yn, pn, qn, hAm, hBm, hxt, hyt, hpq, hnorm⟩ hc
  refine ⟨xn, yn, fun n => c • pn n, fun n => c • qn n,
    fun n => hA _ _ c (hAm n) hc,
    fun n => hB _ _ c (hBm n) hc,
    hxt, hyt, ?_, ?_⟩
  · have : (fun n => c • pn n + c • qn n) = fun n => c • (pn n + qn n) := by
      ext n; rw [smul_add]
    rw [this]
    exact hpq.const_smul c
  · have heq : (fun n => ‖xn n - yn n‖ * ‖c • pn n‖) =
        fun n => c * (‖xn n - yn n‖ * ‖pn n‖) := by
      ext n
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      ring
    rw [heq]
    simpa using hnorm.const_mul c

private lemma hatAdd_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Set (E × E)) : IsClosed (hatAdd A B) := by
  refine IsSeqClosed.isClosed ?_
  intro z w hz hzw
  have hxw : Tendsto (fun k => (z k).1) atTop (nhds w.1) := (continuous_fst.tendsto w).comp hzw
  have hpw : Tendsto (fun k => (z k).2) atTop (nhds w.2) := (continuous_snd.tendsto w).comp hzw
  have hex : ∀ k : ℕ, ∃ (x y p q : E),
      (x, p) ∈ A ∧ (y, q) ∈ B ∧
      dist x (z k).1 < 1 / ((k : ℝ) + 1) ∧
      dist y (z k).1 < 1 / ((k : ℝ) + 1) ∧
      dist (p + q) (z k).2 < 1 / ((k : ℝ) + 1) ∧
      ‖x - y‖ * ‖p‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    rcases hz k with ⟨xn, yn, pn, qn, hAm, hBm, hxt, hyt, hpq, hnorm⟩
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    rcases (Metric.tendsto_atTop.mp hxt) _ hpos with ⟨N1, hN1⟩
    rcases (Metric.tendsto_atTop.mp hyt) _ hpos with ⟨N2, hN2⟩
    rcases (Metric.tendsto_atTop.mp hpq) _ hpos with ⟨N3, hN3⟩
    rcases (Metric.tendsto_atTop.mp hnorm) _ hpos with ⟨N4, hN4⟩
    let n := max (max N1 N2) (max N3 N4)
    have h1 := hN1 n (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 := hN2 n (le_trans (le_max_right _ _) (le_max_left _ _))
    have h3 := hN3 n (le_trans (le_max_left _ _) (le_max_right _ _))
    have h4 := hN4 n (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h4
    exact ⟨xn n, yn n, pn n, qn n, hAm n, hBm n, h1, h2, h3, h4⟩
  choose xn yn pn qn hAm hBm hdx hdy hdp hdn using hex
  have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨xn, yn, pn, qn, hAm, hBm, ?_, ?_, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := (Metric.tendsto_atTop.mp hxw) (ε / 2) (by linarith)
    have h2 := (Metric.tendsto_atTop.mp hinv) (ε / 2) (by linarith)
    rcases h1 with ⟨N1, hN1⟩
    rcases h2 with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun k hk => ?_⟩
    have h1k := hN1 k (le_trans (le_max_left _ _) hk)
    have h2k := hN2 k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2k
    have htri := dist_triangle (xn k) (z k).1 w.1
    linarith [hdx k]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := (Metric.tendsto_atTop.mp hxw) (ε / 2) (by linarith)
    have h2 := (Metric.tendsto_atTop.mp hinv) (ε / 2) (by linarith)
    rcases h1 with ⟨N1, hN1⟩
    rcases h2 with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun k hk => ?_⟩
    have h1k := hN1 k (le_trans (le_max_left _ _) hk)
    have h2k := hN2 k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2k
    have htri := dist_triangle (yn k) (z k).1 w.1
    linarith [hdy k]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := (Metric.tendsto_atTop.mp hpw) (ε / 2) (by linarith)
    have h2 := (Metric.tendsto_atTop.mp hinv) (ε / 2) (by linarith)
    rcases h1 with ⟨N1, hN1⟩
    rcases h2 with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun k hk => ?_⟩
    have h1k := hN1 k (le_trans (le_max_left _ _) hk)
    have h2k := hN2 k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2k
    have htri := dist_triangle (pn k + qn k) (z k).2 w.2
    linarith [hdp k]
  · exact squeeze_zero (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k => (hdn k).le) hinv

private lemma hatAdd_linearConormal (W : Submodule ℝ (ℝ × ℝ)) :
    hatAdd (linearConormal W) (linearConormal W) = linearConormal W := by
  apply Set.Subset.antisymm
  · rintro ⟨x, p⟩ ⟨xn, yn, pn, qn, h1, h2, hxt, _, hpq, _⟩
    have hW_closed : IsClosed (W : Set (ℝ × ℝ)) := Submodule.closed_of_finiteDimensional W
    refine ⟨hW_closed.mem_of_tendsto hxt (Eventually.of_forall fun n => (h1 n).1), ?_⟩
    intro w hw
    have h0 : ∀ n, w.1 * (pn n + qn n).1 + w.2 * (pn n + qn n).2 = 0 := by
      intro n
      have e1 := (h1 n).2 w hw
      have e2 := (h2 n).2 w hw
      simp only [Prod.fst_add, Prod.snd_add]
      linarith
    have ht : Tendsto (fun n => w.1 * (pn n + qn n).1 + w.2 * (pn n + qn n).2)
        atTop (nhds (w.1 * p.1 + w.2 * p.2)) :=
      (((continuous_fst.tendsto p).comp hpq).const_mul w.1).add
        (((continuous_snd.tendsto p).comp hpq).const_mul w.2)
    have ht0 : Tendsto (fun n => w.1 * (pn n + qn n).1 + w.2 * (pn n + qn n).2)
        atTop (nhds 0) := by
      simp only [h0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht0
  · rintro ⟨x, p⟩ ⟨hx, hp⟩
    refine fiberAdd_subset_hatAdd _ _ ⟨p, 0, ⟨hx, hp⟩, ⟨hx, fun w _ => by simp⟩, add_zero p⟩

private lemma cusp_mem_hatAdd :
    (((0 : ℝ), (0 : ℝ)), ((-3 : ℝ), (0 : ℝ))) ∈ hatAdd cuspConormal cuspConormal := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n, 0 < t n := fun n => by dsimp [t]; positivity
  have ht_ne : ∀ n, t n ≠ 0 := fun n => (ht_pos n).ne'
  have ht_zero : Tendsto t atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let xn : ℕ → ℝ × ℝ := fun n => ((t n) ^ 2, (t n) ^ 3)
  let yn : ℕ → ℝ × ℝ := fun n => ((t n) ^ 2, -((t n) ^ 3))
  let pn : ℕ → ℝ × ℝ := fun n => (-(3 / 2 : ℝ), (t n)⁻¹)
  let qn : ℕ → ℝ × ℝ := fun n => (-(3 / 2 : ℝ), -((t n)⁻¹))
  refine ⟨xn, yn, pn, qn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨t n, ht_ne n, rfl, ?_⟩
    dsimp [pn]
    have htn := ht_ne n
    field_simp
    ring
  · intro n
    refine ⟨-(t n), neg_ne_zero.mpr (ht_ne n), ?_, ?_⟩
    · dsimp [yn]; ext <;> ring
    · dsimp [qn]
      have htn := ht_ne n
      field_simp
      ring
  · exact (by simpa using ht_zero.pow 2 : Tendsto (fun n => (t n) ^ 2) atTop (nhds 0)).prodMk_nhds
      (by simpa using ht_zero.pow 3 : Tendsto (fun n => (t n) ^ 3) atTop (nhds 0))
  · exact (by simpa using ht_zero.pow 2 : Tendsto (fun n => (t n) ^ 2) atTop (nhds 0)).prodMk_nhds
      (by simpa using (ht_zero.pow 3).neg : Tendsto (fun n => -((t n) ^ 3)) atTop (nhds 0))
  · have hsum : (fun n => pn n + qn n) = fun _ => ((-3 : ℝ), (0 : ℝ)) := by
      ext n <;> dsimp [pn, qn] <;> ring
    rw [hsum]
    exact tendsto_const_nhds
  · have hbound : ∀ n, ‖xn n - yn n‖ * ‖pn n‖ ≤ 2 * (t n) ^ 2 * (3 / 2 * t n + 1) := by
      intro n
      have htn : 0 < t n := ht_pos n
      have hxy_norm : ‖xn n - yn n‖ = 2 * (t n) ^ 3 := by
        have hsub : xn n - yn n = (0, 2 * (t n) ^ 3) := by ext <;> dsimp [xn, yn] <;> ring
        rw [hsub]
        change max ‖(0 : ℝ)‖ ‖2 * (t n) ^ 3‖ = 2 * (t n) ^ 3
        simp only [norm_zero, Real.norm_eq_abs]
        rw [max_eq_right (abs_nonneg _)]
        exact abs_of_pos (by positivity)
      have hp_norm : ‖pn n‖ ≤ 3 / 2 + (t n)⁻¹ := by
        change max ‖(-(3 / 2 : ℝ))‖ ‖(t n)⁻¹‖ ≤ 3 / 2 + (t n)⁻¹
        simp only [Real.norm_eq_abs]
        have h1 : |(-(3 / 2 : ℝ))| = 3 / 2 := by norm_num
        have h2 : |(t n)⁻¹| = (t n)⁻¹ := abs_of_pos (inv_pos.mpr htn)
        rw [h1, h2]
        exact max_le (by linarith [inv_pos.mpr htn]) (by linarith)
      rw [hxy_norm]
      calc 2 * (t n) ^ 3 * ‖pn n‖
          ≤ 2 * (t n) ^ 3 * (3 / 2 + (t n)⁻¹) :=
            mul_le_mul_of_nonneg_left hp_norm (by positivity)
        _ = 2 * (t n) ^ 2 * (3 / 2 * t n + 1) := by
            have := ht_ne n; field_simp
    have hrhs : Tendsto (fun n => 2 * (t n) ^ 2 * (3 / 2 * t n + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n => 2 * (t n) ^ 2) atTop (nhds (2 * (0 : ℝ) ^ 2)) :=
        (ht_zero.pow 2).const_mul 2
      have h2 : Tendsto (fun n => 3 / 2 * t n + 1) atTop (nhds (3 / 2 * (0 : ℝ) + 1)) :=
        (ht_zero.const_mul (3 / 2)).add_const 1
      simpa using h1.mul h2
    exact squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbound hrhs

private lemma cusp_not_mem_closure :
    (((0 : ℝ), (0 : ℝ)), ((-3 : ℝ), (0 : ℝ))) ∉ closure cuspConormal := by
  intro hmem
  rw [Metric.mem_closure_iff] at hmem
  rcases hmem (1 : ℝ) (by norm_num) with ⟨⟨⟨x1, x2⟩, ⟨a, b⟩⟩, ⟨t, htne, hx, heq⟩, hdist⟩
  simp only [Prod.mk.injEq] at hx
  have hdt : t ^ 2 < 1 := by
    have h1 : dist ((x1, x2), (a, b)) ((0, 0), (-3, 0)) < 1 := by
      rwa [dist_comm] at hdist
    have h2 : dist (x1, x2) ((0 : ℝ), (0 : ℝ)) < 1 :=
      lt_of_le_of_lt (le_max_left _ _) h1
    have h3 : dist x1 (0 : ℝ) < 1 := lt_of_le_of_lt (le_max_left _ _) h2
    rw [hx.1, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg t)] at h3
    exact h3
  have ht_abs : |t| < 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hda : |a + 3| < 1 := by
    have h1 : dist ((x1, x2), (a, b)) ((0, 0), (-3, 0)) < 1 := by
      rwa [dist_comm] at hdist
    have h2 : dist (a, b) ((-3 : ℝ), (0 : ℝ)) < 1 :=
      lt_of_le_of_lt (le_max_right _ _) h1
    have h3 : dist a (-3 : ℝ) < 1 := lt_of_le_of_lt (le_max_left _ _) h2
    rw [Real.dist_eq] at h3
    simpa [sub_neg_eq_add] using h3
  have hdb : |b| < 1 := by
    have h1 : dist ((x1, x2), (a, b)) ((0, 0), (-3, 0)) < 1 := by
      rwa [dist_comm] at hdist
    have h2 : dist (a, b) ((-3 : ℝ), (0 : ℝ)) < 1 :=
      lt_of_le_of_lt (le_max_right _ _) h1
    have h3 : dist b (0 : ℝ) < 1 := lt_of_le_of_lt (le_max_right _ _) h2
    rw [Real.dist_eq, sub_zero] at h3
    exact h3
  have ha_eq : 2 * a = -3 * t * b := by
    have hfac : t * (2 * a + 3 * t * b) = 0 := by linear_combination heq
    have h0 := (mul_eq_zero.mp hfac).resolve_left htne
    linarith
  have ha_bound : |2 * a| < 3 := by
    rw [ha_eq]
    calc |-3 * t * b| = 3 * |t| * |b| := by rw [abs_mul, abs_mul]; norm_num
      _ ≤ 3 * 1 * |b| := by nlinarith [abs_nonneg b]
      _ < 3 * 1 * 1 := by nlinarith
      _ = 3 := by norm_num
  have ha_lt : a < -2 := by
    rw [abs_lt] at hda
    linarith
  rw [abs_lt] at ha_bound
  linarith

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_490096.main :=
  ⟨fun _ _ _ A B => ⟨hatAdd_comm A B, fiberAdd_subset_hatAdd A B,
      fun hA hB => hatAdd_isConic hA hB, hatAdd_isClosed A B⟩,
   hatAdd_linearConormal, cusp_mem_hatAdd, cusp_not_mem_closure⟩
