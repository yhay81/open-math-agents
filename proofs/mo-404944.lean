import OMAStatements.S_mo_404944
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Matrix MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_404944.main := by
  constructor
  · -- Part 1: Root-pair metric norm tr(P⁻¹ U P⁻¹ U) = 8 sinh²((h_i - h_j)/2)
    intro n h i j hij
    dsimp only
    set P : Matrix (Fin n) (Fin n) ℝ := diagonal (fun k => Real.exp (h k))
    set Pinv : Matrix (Fin n) (Fin n) ℝ := diagonal (fun k => Real.exp (-(h k)))
    set K : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun a b => if a = i ∧ b = j then 1 else if a = j ∧ b = i then -1 else 0
    set U : Matrix (Fin n) (Fin n) ℝ := K * P - P * K
    set A : Matrix (Fin n) (Fin n) ℝ := Pinv * U
    have hA_apply : ∀ a b : Fin n,
        A a b = Real.exp (-(h a)) * (K a b * Real.exp (h b) - Real.exp (h a) * K a b) := by
      intro a b
      simp only [A, U, P, Pinv, Matrix.mul_sub, Matrix.sub_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal]
      ring
    have hK_ij : K i j = 1 := by
      simp [K]
    have hK_ji : K j i = -1 := by
      simp [K, hij.symm]
    have hK_other : ∀ a b : Fin n, ¬(a = i ∧ b = j) → ¬(a = j ∧ b = i) → K a b = 0 := by
      intro a b h1 h2
      simp [K, h1, h2]
    have hA_ij : A i j = Real.exp (h j - h i) - 1 := by
      rw [hA_apply, hK_ij, one_mul, mul_one, mul_sub, ← Real.exp_add, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero]
      congr 2
      ring
    have hA_ji : A j i = 1 - Real.exp (h i - h j) := by
      rw [hA_apply, hK_ji]
      have h1 : Real.exp (-(h j)) * (-1 * Real.exp (h i) - Real.exp (h j) * -1) =
          Real.exp (-(h j)) * Real.exp (h j) - Real.exp (-(h j)) * Real.exp (h i) := by ring
      rw [h1, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      congr 2
      ring
    have hA_other : ∀ a b : Fin n, ¬(a = i ∧ b = j) → ¬(a = j ∧ b = i) → A a b = 0 := by
      intro a b h1 h2
      rw [hA_apply, hK_other a b h1 h2]
      ring
    have htr : trace (Pinv * U * Pinv * U) = trace (A * A) := by
      simp only [A, Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag_apply]
    have hdiag_i : (A * A) i i = A i j * A j i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · intro k _ hkj
        rw [hA_other i k (fun h => hkj h.2) (fun h => hij h.1), zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hdiag_j : (A * A) j j = A j i * A i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hki
        rw [hA_other j k (fun h => hij h.1.symm) (fun h => hki h.2), zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hdiag_other : ∀ a : Fin n, a ≠ i → a ≠ j → (A * A) a a = 0 := by
      intro a hai haj
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hA_other a k (fun h => hai h.1) (fun h => haj h.1), zero_mul]
    have hsum : (∑ a : Fin n, (A * A) a a) = (A * A) i i + (A * A) j j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ a ∈ (Finset.univ.erase i).erase j, (A * A) a a = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have haj : a ≠ j := (Finset.mem_erase.mp ha).1
        have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        exact hdiag_other a hai haj
      rw [hrest, add_zero]
    rw [hsum, hdiag_i, hdiag_j, hA_ij, hA_ji, Real.sinh_eq]
    have hprod : Real.exp (h j - h i) * Real.exp (h i - h j) = 1 := by
      rw [← Real.exp_add]
      have : h j - h i + (h i - h j) = 0 := by ring
      rw [this, Real.exp_zero]
    have hsq1 : Real.exp ((h i - h j) / 2) ^ 2 = Real.exp (h i - h j) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq2 : Real.exp (-((h i - h j) / 2)) ^ 2 = Real.exp (h j - h i) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hprod2 : Real.exp ((h i - h j) / 2) * Real.exp (-((h i - h j) / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [hprod, hsq1, hsq2, hprod2]
  · -- Part 2: Exact n = 2 geodesic ball volume
    intro r
    have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
    have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    let F : ℝ → ℝ := fun t => 4 * Real.pi * Real.cosh (t / Real.sqrt 2)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r,
        HasDerivAt F (2 * Real.pi * Real.sqrt 2 * Real.sinh (t / Real.sqrt 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s / Real.sqrt 2) (1 / Real.sqrt 2) t :=
        (hasDerivAt_id t).div_const (Real.sqrt 2)
      have h2 := (h1.cosh).const_mul (4 * Real.pi)
      have hval : 2 * Real.pi * Real.sqrt 2 * Real.sinh (t / Real.sqrt 2) =
          4 * Real.pi * (Real.sinh (t / Real.sqrt 2) * (1 / Real.sqrt 2)) := by
        field_simp [hsq2_ne]
        rw [Real.sq_sqrt (by norm_num)]
        ring
      rw [hval]
      exact h2
    have hint : IntervalIntegrable
        (fun t => 2 * Real.pi * Real.sqrt 2 * Real.sinh (t / Real.sqrt 2)) volume 0 r :=
      (by fun_prop : Continuous _).intervalIntegrable 0 r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, zero_div, Real.cosh_zero]
    ring
