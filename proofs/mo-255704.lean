import OMAStatements.S_mo_255704

open OMA.S_mo_255704

theorem OMA.solution : type_of% @OMA.S_mo_255704.main := by
  intro H _ _ p hp
  constructor
  · intro n t v ht hv s
    by_cases hex : ∃ k : Fin n, s ∈ Set.Ico (t k.castSucc) (t k.succ)
    · obtain ⟨k, hk⟩ := hex
      have huniq : ∀ j : Fin n, j ≠ k → s ∉ Set.Ico (t j.castSucc) (t j.succ) := by
        intro j hjk hj
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hle : j.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
          have ht_le : t j.succ ≤ t k.castSucc := ht.monotone hle
          linarith [hk.1, hj.2]
        · have hle : k.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
          have ht_le : t k.succ ≤ t j.castSucc := ht.monotone hle
          linarith [hk.2, hj.1]
      have hsum : upAtom t v s = v k := by
        dsimp only [upAtom]
        rw [Finset.sum_eq_single k]
        · exact Set.indicator_of_mem hk _
        · intro j _ hjk
          exact Set.indicator_of_notMem (huniq j hjk) _
        · intro hk_abs
          exact (hk_abs (Finset.mem_univ k)).elim
      rw [hsum]
      have hpow_le : ‖v k‖ ^ p ≤ 1 := by
        have h1 : ‖v k‖ ^ p ≤ ∑ j : Fin n, ‖v j‖ ^ p :=
          Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (v j)) p)
            (Finset.mem_univ k)
        exact h1.trans hv
      by_contra hgt1
      push Not at hgt1
      have h1lt : (1 : ℝ) < ‖v k‖ ^ p := Real.one_lt_rpow hgt1 (by linarith)
      linarith
    · push Not at hex
      have hsum : upAtom t v s = 0 := by
        dsimp only [upAtom]
        apply Finset.sum_eq_zero
        intro j _
        exact Set.indicator_of_notMem (hex j) _
      rw [hsum, norm_zero]
      exact zero_le_one
  · intro m c a ha s
    calc ‖∑ j : Fin m, c j • a j s‖
        ≤ ∑ j : Fin m, ‖c j • a j s‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m, ‖c j‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul]
        calc ‖c j‖ * ‖a j s‖ ≤ ‖c j‖ * 1 :=
              mul_le_mul_of_nonneg_left (ha j s) (norm_nonneg (c j))
          _ = ‖c j‖ := mul_one _
