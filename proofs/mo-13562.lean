import OMAStatements.S_mo_13562
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_13562.main := by
  open MeasureTheory in
  have hgeom : ∀ u : ℝ, 0 < u →
      ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) =
        Real.exp (-u) / (1 - Real.exp (-u)) := by
    intro u hu
    have hlt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hnn : 0 ≤ Real.exp (-u) := le_of_lt (Real.exp_pos _)
    have hpow : ∀ n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) = Real.exp (-u) * (Real.exp (-u)) ^ n := by
      intro n
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hnn hlt, div_eq_mul_inv]
  have hgamma : ∀ c k : ℝ, 0 < c → 0 < k →
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (k - 1) =
        Real.Gamma k * c ^ (-k) := by
    intro c k hc hk
    rw [Real.Gamma_eq_integral hk]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => Real.exp (-u) * u ^ (k - 1)) (0 : ℝ) hc
    simp only [mul_zero] at hsub
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (k - 1) =
        ∫ t in Set.Ioi (0 : ℝ), c ^ (1 - k) * (Real.exp (-(c * t)) * (c * t) ^ (k - 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      have ht' : 0 < t := Set.mem_Ioi.mp ht
      rw [Real.mul_rpow (le_of_lt hc) (le_of_lt ht')]
      have hre : c ^ (1 - k) * (Real.exp (-(c * t)) * (c ^ (k - 1) * t ^ (k - 1))) =
          (c ^ (1 - k) * c ^ (k - 1)) * (Real.exp (-c * t) * t ^ (k - 1)) := by ring_nf
      rw [hre, ← Real.rpow_add hc, show (1 - k) + (k - 1) = 0 by ring, Real.rpow_zero, one_mul]
    rw [hcongr, integral_const_mul, hsub, smul_eq_mul]
    have hpow : c ^ (1 - k) * c⁻¹ = c ^ (-k) := by
      rw [← Real.rpow_neg_one c, ← Real.rpow_add hc]
      congr 1
      ring
    calc
      c ^ (1 - k) * (c⁻¹ * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (k - 1))
          = (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (k - 1)) * (c ^ (1 - k) * c⁻¹) := by ring
      _ = (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (k - 1)) * c ^ (-k) := by rw [hpow]
  have hgamma_int : ∀ c k : ℝ, 0 < c → 0 < k →
      IntegrableOn (fun t : ℝ => Real.exp (-c * t) * t ^ (k - 1)) (Set.Ioi 0) := by
    intro c k hc hk
    have h1 : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) (fun x => Real.exp (-x) * x ^ (k - 1))) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent hk)
    have h2 : Integrable (fun t : ℝ =>
        Set.indicator (Set.Ioi (0 : ℝ)) (fun x => Real.exp (-x) * x ^ (k - 1)) (c * t)) :=
      h1.comp_mul_left' (ne_of_gt hc)
    have h3 : IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * (c * t) ^ (k - 1)) (Set.Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine h2.congr (Filter.Eventually.of_forall (fun t => ?_))
      by_cases ht : 0 < t
      · have hct : 0 < c * t := mul_pos hc ht
        simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), Set.indicator_of_mem (Set.mem_Ioi.mpr hct)]
      · have hct : ¬ (0 < c * t) := fun h => ht (pos_of_mul_pos_right h (le_of_lt hc))
        simp [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht),
          Set.indicator_of_notMem (show c * t ∉ Set.Ioi (0 : ℝ) from hct)]
    refine (h3.const_mul (c ^ (1 - k))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := Set.mem_Ioi.mp ht
    rw [Real.mul_rpow (le_of_lt hc) (le_of_lt ht')]
    have hre : c ^ (1 - k) * (Real.exp (-(c * t)) * (c ^ (k - 1) * t ^ (k - 1))) =
        (c ^ (1 - k) * c ^ (k - 1)) * (Real.exp (-c * t) * t ^ (k - 1)) := by ring_nf
    rw [hre, ← Real.rpow_add hc, show (1 - k) + (k - 1) = 0 by ring, Real.rpow_zero, one_mul]
  refine ⟨?_, hgeom, hgamma, ?_, ?_⟩
  · -- Part 1: Transpose identity
    intro m A t n
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · -- Part 4: 1D Shintani integral representation
    intro a k ha hk
    have hk0 : 0 < k := by linarith
    have hGpos : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk0
    have hsumm : Summable (fun n : ℕ => (a * ((n + 1 : ℕ) : ℝ)) ^ (-k)) := by
      have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ k)⁻¹) := Real.summable_nat_rpow_inv.mpr hk
      have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ k)⁻¹) :=
        (summable_nat_add_iff 1).mpr hnat
      have heq : (fun n : ℕ => (a * ((n + 1 : ℕ) : ℝ)) ^ (-k)) =
          fun n : ℕ => a ^ (-k) * (((n + 1 : ℕ) : ℝ) ^ k)⁻¹ := by
        ext n
        have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [Real.mul_rpow (le_of_lt ha) (le_of_lt hn), Real.rpow_neg (le_of_lt hn)]
      rw [heq]
      exact hshift.mul_left _
    have hterm_lint : ∀ n : ℕ,
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(((n + 1 : ℕ) : ℝ) * a) * t) * t ^ (k - 1)) =
        ENNReal.ofReal (Real.Gamma k * (a * ((n + 1 : ℕ) : ℝ)) ^ (-k)) := by
      intro n
      have hc : 0 < ((n + 1 : ℕ) : ℝ) * a := by positivity
      have hint := hgamma_int (((n + 1 : ℕ) : ℝ) * a) k hc hk0
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          fun t => Real.exp (-(((n + 1 : ℕ) : ℝ) * a) * t) * t ^ (k - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt (Set.mem_Ioi.mp ht)) _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hgamma _ k hc hk0, mul_comm a]
    have hlint_eq :
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1)) =
        ENNReal.ofReal (Real.Gamma k * ∑' n : ℕ, (a * ((n + 1 : ℕ) : ℝ)) ^ (-k)) := by
      have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1)) =
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(((n + 1 : ℕ) : ℝ) * a) * t) * t ^ (k - 1)) := by
        intro t ht
        have hat : 0 < a * t := mul_pos ha (Set.mem_Ioi.mp ht)
        have hgs : Summable (fun n : ℕ => Real.exp (-(((n + 1 : ℕ) : ℝ) * a) * t) * t ^ (k - 1)) := by
          have hlt : Real.exp (-(a * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          have h1 : Summable (fun n : ℕ => (Real.exp (-(a * t))) ^ n) :=
            summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hlt
          have h2 : (fun n : ℕ => Real.exp (-(((n + 1 : ℕ) : ℝ) * a) * t) * t ^ (k - 1)) =
              fun n : ℕ => (Real.exp (-(a * t)) * t ^ (k - 1)) * (Real.exp (-(a * t))) ^ n := by
            ext n
            rw [← Real.exp_nat_mul, show Real.exp (-(a * t)) * t ^ (k - 1) * Real.exp (n * -(a * t)) =
              (Real.exp (-(a * t)) * Real.exp (n * -(a * t))) * t ^ (k - 1) by ring, ← Real.exp_add]
            congr 2
            push_cast
            ring
          rw [h2]
          exact h1.mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun n => mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt (Set.mem_Ioi.mp ht)) _))
          hgs]
        congr 1
        rw [tsum_mul_right]
        congr 1
        have hrew : (fun n : ℕ => Real.exp (-(((n + 1 : ℕ) : ℝ) * a) * t)) =
            fun n : ℕ => Real.exp (-(((n + 1 : ℕ) : ℝ) * (a * t))) := by
          ext n; congr 1; ring
        rw [hrew, hgeom (a * t) hat]
        have : -a * t = -(a * t) := by ring
        rw [this]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
      rw [lintegral_tsum (fun n => by
        refine (Continuous.measurable ?_).aemeasurable
        exact ENNReal.continuous_ofReal.comp
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_id.rpow_const (fun _ => Or.inr (by linarith)))))]
      simp_rw [hterm_lint]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (le_of_lt hGpos) (Real.rpow_nonneg (by positivity) _))
        (hsumm.mul_left _), tsum_mul_left]
    have hnn_lhs : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun t => (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hat : 0 < a * t := mul_pos ha (Set.mem_Ioi.mp ht)
      have hden : 0 < 1 - Real.exp (-a * t) := by
        have : Real.exp (-a * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      exact mul_nonneg (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hden))
        (Real.rpow_nonneg (le_of_lt (Set.mem_Ioi.mp ht)) _)
    have hmeas_lhs : AEStronglyMeasurable
        (fun t : ℝ => (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hc1 : ContinuousOn (fun t : ℝ => Real.exp (-a * t)) (Set.Ioi 0) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hc2 : ContinuousOn (fun t : ℝ => 1 - Real.exp (-a * t)) (Set.Ioi 0) :=
        continuousOn_const.sub hc1
      have hc3 : ContinuousOn (fun t : ℝ => t ^ (k - 1)) (Set.Ioi 0) :=
        continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt (Set.mem_Ioi.mp ht)))
      exact (hc1.div hc2 (fun t ht => by
        have : Real.exp (-a * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht])
        linarith)).mul hc3
    have hint_eq_lint := integral_eq_lintegral_of_nonneg_ae hnn_lhs hmeas_lhs
    rw [hint_eq_lint, hlint_eq, ENNReal.toReal_ofReal
      (mul_nonneg (le_of_lt hGpos) (tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)))]
    rw [inv_mul_cancel_left₀ (ne_of_gt hGpos)]
  · -- Part 5: Diagonal factorization
    intro m a k ha _hk
    have hfactor : ∀ j : Fin m,
        ∑' n : ℕ, (a j * ((n + 1 : ℕ) : ℝ)) ^ (-k) =
          (a j) ^ (-k) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-k) := by
      intro j
      have hterm : ∀ n : ℕ, (a j * ((n + 1 : ℕ) : ℝ)) ^ (-k) =
          (a j) ^ (-k) * ((n + 1 : ℕ) : ℝ) ^ (-k) := by
        intro n
        exact Real.mul_rpow (le_of_lt (ha j)) (by positivity)
      simp_rw [hterm, tsum_mul_left]
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
