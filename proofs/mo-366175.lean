import OMAStatements.S_mo_366175
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory intervalIntegral

private lemma integral_indicator_Icc_mul {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    (∫ s in (0 : ℝ)..1, (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) s * g s) =
      ∫ s in (0 : ℝ)..a, g s := by
  have hint1 : IntervalIntegrable
      (fun s => (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) s * g s) volume 0 a := by
    have hcongr : EqOn (fun s => (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) s * g s) g (Icc 0 a) := by
      intro s hs
      simp [Set.indicator_of_mem hs]
    exact (hg.mono (Icc_subset_Icc_right ha1) |>.congr hcongr |>.intervalIntegrable_of_Icc ha0)
  have hint2 : IntervalIntegrable
      (fun s => (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) s * g s) volume a 1 := by
    have hzero : EqOn (fun s => (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) s * g s)
        (fun _ => (0 : ℝ)) (Ioc a 1) := by
      intro s hs
      have hnot : s ∉ Icc (0 : ℝ) a := fun h => not_lt_of_ge h.2 hs.1
      simp [Set.indicator_of_notMem hnot]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha1]
    exact (integrableOn_zero (μ := volume) (s := Ioc a 1)).congr_fun hzero.symm measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpart1 : (∫ s in (0 : ℝ)..a, (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) s * g s) =
      ∫ s in (0 : ℝ)..a, g s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ha0] at hs
    simp [Set.indicator_of_mem hs]
  have hpart2 : (∫ s in a..1, (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) s * g s) = 0 := by
    rw [intervalIntegral.integral_of_le ha1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    have hnot : s ∉ Icc (0 : ℝ) a := fun h => not_lt_of_ge h.2 hs.1
    simp [Set.indicator_of_notMem hnot]
  rw [hpart1, hpart2, add_zero]

private lemma integrable_indicator_Icc_mul {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun s => (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) s * g s) volume 0 1 := by
  have h1 : IntervalIntegrable
      (fun s => (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) s * g s) volume 0 a := by
    have hcongr : EqOn (fun s => (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) s * g s) g (Icc 0 a) := by
      intro s hs; simp [Set.indicator_of_mem hs]
    exact (hg.mono (Icc_subset_Icc_right ha1) |>.congr hcongr |>.intervalIntegrable_of_Icc ha0)
  have h2 : IntervalIntegrable
      (fun s => (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) s * g s) volume a 1 := by
    have hzero : EqOn (fun s => (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) s * g s)
        (fun _ => (0 : ℝ)) (Ioc a 1) := by
      intro s hs
      have hnot : s ∉ Icc (0 : ℝ) a := fun h => not_lt_of_ge h.2 hs.1
      simp [Set.indicator_of_notMem hnot]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha1]
    exact (integrableOn_zero (μ := volume) (s := Ioc a 1)).congr_fun hzero.symm measurableSet_Ioc
  exact h1.trans h2

theorem OMA.solution : type_of% @OMA.S_mo_366175.main := by
  intro n t c ht
  have hind_scale : ∀ (i : Fin n) (s : ℝ),
      (Icc (0 : ℝ) (t i)).indicator (fun _ => c i) s =
        c i * (Icc (0 : ℝ) (t i)).indicator (fun _ => (1 : ℝ)) s := by
    intro i s
    by_cases hs : s ∈ Icc (0 : ℝ) (t i)
    · simp [Set.indicator_of_mem hs]
    · simp [Set.indicator_of_notMem hs]
  constructor
  · -- Part 1: Pairing identity ∇_h F = ⟨D F, h'⟩_{L²([0,1])}
    intro h h' hh0 hh'_cont hh_deriv
    have hrew : (fun s => (∑ i : Fin n, (Icc (0 : ℝ) (t i)).indicator (fun _ => c i) s) * h' s) =
        fun s => ∑ i : Fin n, c i * ((Icc (0 : ℝ) (t i)).indicator (fun _ => (1 : ℝ)) s * h' s) := by
      ext s
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hind_scale i s, mul_assoc]
    rw [hrew, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul,
        integral_indicator_Icc_mul (ht i).1 (ht i).2 hh'_cont]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t i)
        (fun s hs => by
          rw [uIcc_of_le (ht i).1] at hs
          exact hh_deriv s ⟨hs.1, le_trans hs.2 (ht i).2⟩)
        ((hh'_cont.mono (Icc_subset_Icc_right (ht i).2)).intervalIntegrable_of_Icc (ht i).1)
      rw [hftc, hh0, sub_zero]
    · intro i _
      exact (integrable_indicator_Icc_mul (ht i).1 (ht i).2 hh'_cont).const_mul (c i)
  · -- Part 2: Norm isometry ‖D F‖²_{L²([0,1])} = ∑_{i, j} c_i c_j min(t_i, t_j)
    have hind_prod : ∀ (i j : Fin n) (s : ℝ),
        (Icc (0 : ℝ) (t i)).indicator (fun _ => (1 : ℝ)) s *
          (Icc (0 : ℝ) (t j)).indicator (fun _ => (1 : ℝ)) s =
          (Icc (0 : ℝ) (min (t i) (t j))).indicator (fun _ => (1 : ℝ)) s * 1 := by
      intro i j s
      rw [mul_one]
      by_cases hsi : s ∈ Icc (0 : ℝ) (t i) <;> by_cases hsj : s ∈ Icc (0 : ℝ) (t j)
      · have hsm : s ∈ Icc (0 : ℝ) (min (t i) (t j)) := ⟨hsi.1, le_min hsi.2 hsj.2⟩
        simp [Set.indicator_of_mem hsi, Set.indicator_of_mem hsj, Set.indicator_of_mem hsm]
      · have hsm : s ∉ Icc (0 : ℝ) (min (t i) (t j)) := fun h =>
          hsj ⟨h.1, le_trans h.2 (min_le_right _ _)⟩
        simp [Set.indicator_of_mem hsi, Set.indicator_of_notMem hsj, Set.indicator_of_notMem hsm]
      · have hsm : s ∉ Icc (0 : ℝ) (min (t i) (t j)) := fun h =>
          hsi ⟨h.1, le_trans h.2 (min_le_left _ _)⟩
        simp [Set.indicator_of_notMem hsi, Set.indicator_of_mem hsj, Set.indicator_of_notMem hsm]
      · have hsm : s ∉ Icc (0 : ℝ) (min (t i) (t j)) := fun h =>
          hsi ⟨h.1, le_trans h.2 (min_le_left _ _)⟩
        simp [Set.indicator_of_notMem hsi, Set.indicator_of_notMem hsj, Set.indicator_of_notMem hsm]
    have hrew : (fun s => (∑ i : Fin n, (Icc (0 : ℝ) (t i)).indicator (fun _ => c i) s) ^ 2) =
        fun s => ∑ i : Fin n, ∑ j : Fin n,
          (c i * c j) * ((Icc (0 : ℝ) (min (t i) (t j))).indicator (fun _ => (1 : ℝ)) s * 1) := by
      ext s
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hind_scale i s, hind_scale j s, ← hind_prod i j s]
      ring
    rw [hrew, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hm0 : 0 ≤ min (t i) (t j) := le_min (ht i).1 (ht j).1
        have hm1 : min (t i) (t j) ≤ 1 := le_trans (min_le_left _ _) (ht i).2
        rw [intervalIntegral.integral_const_mul,
          integral_indicator_Icc_mul hm0 hm1 continuousOn_const]
        simp [intervalIntegral.integral_const]
      · intro j _
        have hm0 : 0 ≤ min (t i) (t j) := le_min (ht i).1 (ht j).1
        have hm1 : min (t i) (t j) ≤ 1 := le_trans (min_le_left _ _) (ht i).2
        exact (integrable_indicator_Icc_mul hm0 hm1 continuousOn_const).const_mul (c i * c j)
    · intro i _
      have hsum := IntervalIntegrable.sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun j s => (c i * c j) *
          ((Icc (0 : ℝ) (min (t i) (t j))).indicator (fun _ => (1 : ℝ)) s * 1))
        (μ := volume) (a := (0 : ℝ)) (b := 1) fun j _ => by
          have hm0 : 0 ≤ min (t i) (t j) := le_min (ht i).1 (ht j).1
          have hm1 : min (t i) (t j) ≤ 1 := le_trans (min_le_left _ _) (ht i).2
          exact (integrable_indicator_Icc_mul hm0 hm1 continuousOn_const).const_mul (c i * c j)
      have heq : (∑ x : Fin n, fun s : ℝ => (c i * c x) *
            ((Icc (0 : ℝ) (min (t i) (t x))).indicator (fun _ => (1 : ℝ)) s * 1)) =
          fun s : ℝ => ∑ x : Fin n, (c i * c x) *
            ((Icc (0 : ℝ) (min (t i) (t x))).indicator (fun _ => (1 : ℝ)) s * 1) := by
        ext s
        simp [Finset.sum_apply]
      rwa [heq] at hsum
