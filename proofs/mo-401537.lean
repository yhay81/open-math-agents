import OMAStatements.S_mo_401537
import Mathlib

open OMA.S_mo_401537

theorem OMA.solution : type_of% @OMA.S_mo_401537.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [hypMat]
    · simp [hypMat, Matrix.det_fin_two]
    · intro v
      refine ⟨v 0 * v 1, ?_⟩
      simp [quadEval, Fin.sum_univ_two, hypMat]
      ring
    · intro v hv
      simp [quadEval, Fin.sum_univ_two, hypMat] at hv
      have h2 : 2 * (v 0 * v 1) = 1 := by linarith
      omega
  · intro r
    have hq1 : ∀ v : Fin r → ℤ, quadEval 1 v = ∑ i : Fin r, (v i) ^ 2 := fun v => by
      unfold quadEval
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp [Matrix.one_apply_eq, sq]
      · intro j _ hj; simp [Matrix.one_apply_ne hj.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    refine ⟨Matrix.isSymm_one, Matrix.det_one, fun v hv => ?_, ?_⟩
    · rw [hq1]
      by_contra h
      push Not at h
      have h0 : ∑ i : Fin r, (v i) ^ 2 = 0 :=
        le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).mp h0
      exact hv (funext fun i => sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
    · let f : Fin r × Bool → {v : Fin r → ℤ // quadEval 1 v = 1} := fun ⟨i, b⟩ =>
        ⟨Pi.single i (if b then 1 else -1), by
          rw [hq1, Finset.sum_eq_single i]
          · cases b <;> simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro hi; exact absurd (Finset.mem_univ i) hi⟩
      have hbij : Function.Bijective f := by
        refine ⟨?_, ?_⟩
        · rintro ⟨i1, b1⟩ ⟨i2, b2⟩ heq
          have hv := congrArg Subtype.val heq
          have hi : i1 = i2 := by
            by_contra hne
            have h := congrFun hv i1
            simp only [f, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h
            cases b1 <;> norm_num at h
          subst hi
          have h := congrFun hv i1
          simp only [f, Pi.single_eq_same] at h
          cases b1 <;> cases b2 <;> first | rfl | (norm_num at h)
        · rintro ⟨v, hv⟩
          rw [hq1] at hv
          have hex : ∃ i : Fin r, v i ≠ 0 := by
            by_contra h
            push Not at h
            simp [h] at hv
          obtain ⟨i, hi⟩ := hex
          have hge : 1 ≤ (v i) ^ 2 := by
            have : v i ≤ -1 ∨ 1 ≤ v i := by omega
            rcases this with h | h <;> nlinarith
          have hrest : ∀ j : Fin r, j ≠ i → v j = 0 := by
            intro j hj
            have hsum : (v i) ^ 2 + (v j) ^ 2 ≤ ∑ k : Fin r, (v k) ^ 2 := by
              have hsub : ({i, j} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (v k))
              rwa [Finset.sum_pair hj.symm] at hle
            nlinarith
          have hsq1 : (v i) ^ 2 = 1 := by
            have hsum_eq : ∑ k : Fin r, (v k) ^ 2 = (v i) ^ 2 := by
              rw [Finset.sum_eq_single i]
              · intro j _ hj; simp [hrest j hj]
              · intro hi'; exact absurd (Finset.mem_univ i) hi'
            linarith
          have hvi : v i = 1 ∨ v i = -1 := by
            have : v i ≤ -1 ∨ 1 ≤ v i := by omega
            rcases this with h | h <;> [right; left] <;> nlinarith
          rcases hvi with h1 | hm1
          · refine ⟨(i, true), Subtype.ext (funext fun j => ?_)⟩
            by_cases hj : j = i
            · subst hj; simp [f, h1]
            · simp [f, Pi.single_eq_of_ne hj, hrest j hj]
          · refine ⟨(i, false), Subtype.ext (funext fun j => ?_)⟩
            by_cases hj : j = i
            · subst hj; simp [f, hm1]
            · simp [f, Pi.single_eq_of_ne hj, hrest j hj]
      rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  · norm_num
  · intro b2p b2m
    dsimp only
    exact ⟨by ring, by ring, ⟨b2m + 1, by ring⟩⟩
