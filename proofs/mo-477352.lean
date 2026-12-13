import OMAStatements.S_mo_477352
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_mo_477352 MeasureTheory Set

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ in Ioi 0, Real.exp (-a * t) = a⁻¹ := by
  have h1 := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x)) (0 : ℝ) ha
  simp only [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one] at h1
  convert h1 using 1
  congr 1
  ext t
  ring_nf

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) := by
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(Real.exp (-a * x) / a)) (Real.exp (-a * t)) t := by
    intro t _
    have hmul : HasDerivAt (fun x : ℝ => -a * x) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have h1 := (hmul.exp.div_const a).neg
    have hval : -(Real.exp (-a * t) * -a / a) = Real.exp (-a * t) := by
      field_simp [ne_of_gt ha]
    rw [← hval]
    exact h1
  have ht : Filter.Tendsto (fun x : ℝ => -(Real.exp (-a * x) / a)) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun x : ℝ => a * x) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id
    have hneg : Filter.Tendsto (fun x : ℝ => -a * x) Filter.atTop Filter.atBot := by
      have h1 := Filter.tendsto_neg_atTop_atBot.comp hmul
      have hfun : (Neg.neg ∘ fun x : ℝ => a * x) = fun x : ℝ => -a * x := by
        ext x; simp [neg_mul]
      rwa [hfun] at h1
    have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-a * x)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using (hexp.div_const a).neg
  exact integrableOn_Ioi_deriv_of_nonneg' hd (fun t _ => le_of_lt (Real.exp_pos _)) ht

theorem OMA.solution : type_of% @OMA.S_mo_477352.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam y hlam
    set a : ℝ := Real.sqrt lam
    have ha : 0 < a := Real.sqrt_pos.mpr hlam
    have ha_sq : a ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
    refine ⟨?_, ?_⟩
    · simp [resolventKernel1D]
      rfl
    · simp only [resolventKernel1D]
      rw [integral_const_mul]
      have hshift :
          (∫ y' : ℝ, Real.exp (-a * |y - y'|)) = ∫ t : ℝ, Real.exp (-a * |t|) :=
        integral_sub_left_eq_self (fun t : ℝ => Real.exp (-a * |t|)) volume y
      rw [hshift]
      have hint_pos : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Ioi 0) := by
        refine (integrableOn_exp_neg_mul_Ioi ha).congr_fun (fun t ht => ?_) measurableSet_Ioi
        rw [abs_of_pos ht]
      have hint_neg : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Iic 0) := by
        have hcomp := (integrableOn_exp_neg_mul_Ioi ha).comp_neg
        have hneg_Ioi : -(Ioi (0 : ℝ)) = Iio (0 : ℝ) := by
          ext t
          simp [mem_Iio]
        rw [hneg_Ioi] at hcomp
        have hIic : IntegrableOn (fun t : ℝ => Real.exp (-a * -t)) (Iic 0) := by
          rw [← Iio_union_right]
          exact hcomp.union (integrableOn_singleton (hx := by simp))
        refine hIic.congr_fun (fun t ht => ?_) measurableSet_Iic
        rw [abs_of_nonpos ht]
      have hunion : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi (a := (0 : ℝ))).symm
      have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) := Iic_disjoint_Ioi le_rfl
      have hsplit :
          (∫ t : ℝ, Real.exp (-a * |t|)) =
            (∫ t in Iic (0 : ℝ), Real.exp (-a * |t|)) +
              (∫ t in Ioi (0 : ℝ), Real.exp (-a * |t|)) := by
        rw [← setIntegral_univ, hunion, setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos]
      have hIoi_val : (∫ t in Ioi (0 : ℝ), Real.exp (-a * |t|)) = a⁻¹ := by
        rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [abs_of_pos ht])]
        exact integral_exp_neg_mul_Ioi ha
      have hIic_val : (∫ t in Iic (0 : ℝ), Real.exp (-a * |t|)) = a⁻¹ := by
        rw [setIntegral_congr_fun measurableSet_Iic (fun t ht => by rw [abs_of_nonpos ht]),
          integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
        have hneg := integral_neg_eq_self (fun t : ℝ => (Iio (0 : ℝ)).indicator (fun x => Real.exp (-a * -x)) t) volume
        rw [← hneg]
        have hind :
            (fun t : ℝ => (Iio (0 : ℝ)).indicator (fun x => Real.exp (-a * -x)) (-t)) =
              (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-a * t)) := by
          ext t
          by_cases ht : 0 < t
          · have hnt : -t ∈ Iio (0 : ℝ) := by simp [mem_Iio, ht]
            simp [Set.indicator_of_mem hnt, Set.indicator_of_mem (mem_Ioi.mpr ht)]
          · have hnt : -t ∉ Iio (0 : ℝ) := by simp [mem_Iio, ht]
            simp [Set.indicator_of_notMem hnt, Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
        rw [hind, integral_indicator measurableSet_Ioi]
        exact integral_exp_neg_mul_Ioi ha
      rw [hsplit, hIic_val, hIoi_val]
      have ha_ne : a ≠ 0 := ne_of_gt ha
      change (1 / (2 * a)) * (a⁻¹ + a⁻¹) = 1 / lam
      rw [← ha_sq]
      field_simp [ha_ne]
      ring
  · intro n T i hTsymm
    have hid : (T * T) i i = (T i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (T i j) ^ 2 := by
      simp only [Matrix.mul_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hji : T j i = T i j := by
          have h := congrFun (congrFun hTsymm i) j
          simpa [Matrix.transpose_apply] using h
        rw [hji, sq]
    refine ⟨hid, ?_⟩
    rw [hid]
    constructor
    · intro heq j hji
      have hsum0 : ∑ k ∈ Finset.univ.erase i, (T i k) ^ 2 = 0 := by linarith
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have hsq0 : (T i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (T i k)).mp hsum0 j hj_mem
      exact sq_eq_zero_iff.mp hsq0
    · intro hzero
      have hsum0 : ∑ k ∈ Finset.univ.erase i, (T i k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hzero k (Finset.mem_erase.mp hk).1, zero_pow two_ne_zero]
      linarith
  · dsimp only
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
