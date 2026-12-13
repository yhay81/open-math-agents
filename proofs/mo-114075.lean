import OMAStatements.S_mo_114075
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

private noncomputable def polyAntideriv (a : ℝ) (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ p.support, p.coeff k * (x ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1)

private lemma polyAntideriv_self (a : ℝ) (p : Polynomial ℝ) :
    polyAntideriv a p a = 0 := by
  simp [polyAntideriv]

private lemma hasDerivAt_polyAntideriv (a : ℝ) (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (polyAntideriv a p) (p.eval x) x := by
  unfold polyAntideriv
  have hsum :
      HasDerivAt
        (fun x => ∑ k ∈ p.support, p.coeff k * (x ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1))
        (∑ k ∈ p.support, p.coeff k * x ^ k) x := by
    apply HasDerivAt.fun_sum
    intro k _
    have hpow : HasDerivAt (fun x : ℝ => x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
      simpa using hasDerivAt_pow (k + 1) x
    have hsub : HasDerivAt (fun x : ℝ => x ^ (k + 1) - a ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
      simpa using hpow.sub_const (a ^ (k + 1))
    have hmul : HasDerivAt (fun x : ℝ => p.coeff k * (x ^ (k + 1) - a ^ (k + 1)))
        (p.coeff k * (((k + 1 : ℕ) : ℝ) * x ^ k)) x :=
      hsub.const_mul (p.coeff k)
    have hdiv : HasDerivAt (fun x : ℝ => p.coeff k * (x ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1))
        (p.coeff k * (((k + 1 : ℕ) : ℝ) * x ^ k) / ((k : ℝ) + 1)) x :=
      hmul.div_const ((k : ℝ) + 1)
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have heq : p.coeff k * (((k + 1 : ℕ) : ℝ) * x ^ k) / ((k : ℝ) + 1) = p.coeff k * x ^ k := by
      push_cast
      field_simp [hne]
    exact heq ▸ hdiv
  have heval : ∑ k ∈ p.support, p.coeff k * x ^ k = p.eval x := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact heval ▸ hsum

private lemma abs_sub_le_of_deriv_bound {g g' : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hga : g a = 0) (hM : 0 ≤ M)
    (hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hbound : ∀ x ∈ Set.Icc a b, |g' x| ≤ M) :
    ∀ x ∈ Set.Icc a b, |g x| ≤ M * (b - a) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [hga, abs_zero]
    exact mul_nonneg hM (sub_nonneg.mpr (le_of_lt hab))
  · have hcont : ContinuousOn g (Set.Icc a x) :=
      fun t _ => (hderiv t).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Set.Ioo a x, HasDerivAt g (g' t) t := fun t _ => hderiv t
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hax hcont hd
    have hxa : 0 < x - a := sub_pos.mpr hax
    have hgx : g x = g' c * (x - a) := by
      have hne : x - a ≠ 0 := ne_of_gt hxa
      rw [hga, sub_zero] at hslope
      field_simp [hne] at hslope
      linarith
    have hc_mem : c ∈ Set.Icc a b := ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hx.2⟩
    rw [hgx, abs_mul, abs_of_pos hxa]
    calc
      |g' c| * (x - a) ≤ M * (x - a) := mul_le_mul_of_nonneg_right (hbound c hc_mem) (le_of_lt hxa)
      _ ≤ M * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hM

theorem OMA.solution : type_of% @OMA.S_mo_114075.main := by
  intro a b hab f hf
  have happrox : ∀ n : ℕ, ∃ p : Polynomial ℝ,
      ∀ x ∈ Set.Icc a b, |p.eval x - f x| < 1 / ((n : ℝ) + 1) :=
    fun n => exists_polynomial_near_of_continuousOn a b f hf (1 / ((n : ℝ) + 1)) (by positivity)
  choose p hp using happrox
  let Fseq : ℕ → ℝ → ℝ := fun n x => polyAntideriv a (p n) x
  have hFseq_diff : ∀ n m : ℕ, ∀ x ∈ Set.Icc a b,
      |Fseq n x - Fseq m x| ≤ (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) * (b - a) := by
    intro n m x hx
    have hderiv : ∀ t : ℝ, HasDerivAt (fun t => Fseq n t - Fseq m t)
        ((p n).eval t - (p m).eval t) t :=
      fun t => (hasDerivAt_polyAntideriv a (p n) t).sub (hasDerivAt_polyAntideriv a (p m) t)
    have hga : Fseq n a - Fseq m a = 0 := by simp [Fseq, polyAntideriv_self]
    have hM : 0 ≤ 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by positivity
    have hbd : ∀ t ∈ Set.Icc a b, |(p n).eval t - (p m).eval t| ≤
        1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
      intro t ht
      have h1 := hp n t ht
      have h2 := hp m t ht
      have htri : |(p n).eval t - (p m).eval t| ≤ |(p n).eval t - f t| + |(p m).eval t - f t| := by
        calc
          |(p n).eval t - (p m).eval t| = |((p n).eval t - f t) - ((p m).eval t - f t)| := by
            ring_nf
          _ ≤ |(p n).eval t - f t| + |(p m).eval t - f t| := abs_sub _ _
      linarith
    exact abs_sub_le_of_deriv_bound hab hga hM hderiv hbd x hx
  have hcauchy : ∀ x ∈ Set.Icc a b, CauchySeq (fun n => Fseq n x) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (b - a) / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hba : 0 < b - a := sub_pos.mpr hab
    have hm1 : 2 * (b - a) / ε < (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hn1 : 2 * (b - a) / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h1 : (1 / ((m : ℝ) + 1)) * (b - a) < ε / 2 := by
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hε] at hm1
      rw [one_div_mul_eq_div, div_lt_iff₀ hpos]
      linarith
    have h2 : (1 / ((n : ℝ) + 1)) * (b - a) < ε / 2 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hε] at hn1
      rw [one_div_mul_eq_div, div_lt_iff₀ hpos]
      linarith
    have hle := hFseq_diff m n x hx
    linarith
  let F : ℝ → ℝ := fun x => Filter.limUnder Filter.atTop (fun n => Fseq n x)
  have htendsto : ∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n => Fseq n x) Filter.atTop (nhds (F x)) := by
    intro x hx
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy x hx)
    have hFL : F x = L := hL.limUnder_eq
    rwa [hFL]
  have hFa : F a = 0 := by
    have h1 : Filter.Tendsto (fun n => Fseq n a) Filter.atTop (nhds 0) := by
      simp [Fseq, polyAntideriv_self]
    exact tendsto_nhds_unique (htendsto a (Set.left_mem_Icc.mpr (le_of_lt hab))) h1
  have hunifF : TendstoUniformlyOn Fseq F Filter.atTop (Set.Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [dist_comm, Real.dist_eq]
    have hle_lim : |Fseq n x - F x| ≤ (1 / ((n : ℝ) + 1)) * (b - a) := by
      have hcont_sub : Filter.Tendsto (fun m => |Fseq n x - Fseq m x|) Filter.atTop
          (nhds |Fseq n x - F x|) :=
        ((tendsto_const_nhds.sub (htendsto x hx)).abs)
      have hcont_rhs : Filter.Tendsto (fun m : ℕ => (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) * (b - a))
          Filter.atTop (nhds ((1 / ((n : ℝ) + 1) + 0) * (b - a))) := by
        have hinv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact (tendsto_const_nhds.add hinv).mul_const (b - a)
      have h := le_of_tendsto_of_tendsto' hcont_sub hcont_rhs (fun m => hFseq_diff n m x hx)
      simpa using h
    have hba : 0 < b - a := sub_pos.mpr hab
    have hn1 : (b - a) / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hlt : (1 / ((n : ℝ) + 1)) * (b - a) < ε := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hε] at hn1
      rw [one_div_mul_eq_div, div_lt_iff₀ hpos]
      linarith
    linarith
  have hcontF : ContinuousOn F (Set.Icc a b) :=
    hunifF.continuousOn ((Filter.Eventually.of_forall fun n =>
      fun x _ => (hasDerivAt_polyAntideriv a (p n) x).continuousAt.continuousWithinAt).frequently)
  have hunif_p : TendstoUniformlyOn (fun n x => (p n).eval x) f Filter.atTop (Set.Ioo a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [dist_comm, Real.dist_eq]
    have h1 := hp n x (Set.Ioo_subset_Icc_self hx)
    have hn1 : 1 / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hε] at hn1
      rw [div_lt_iff₀ hpos]
      linarith
    linarith
  refine ⟨F, hFa, hcontF, fun x hx => ?_⟩
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif_p
    (Filter.Eventually.of_forall fun n y _ => hasDerivAt_polyAntideriv a (p n) y)
    (fun y hy => htendsto y (Set.Ioo_subset_Icc_self hy)) hx
