import OMAStatements.S_mo_499780

/-!
Proof for MathOverflow 499780: `[(x, a)] ↦ a • x` is a distance-preserving bijection from
the metric cone `MetricCone n` over `S^{n-1}` onto `EuclideanSpace ℝ (Fin n)` for `n ≥ 1`.
Credit: @yhay81
-/

open OMA.S_mo_499780 in
theorem OMA.solution : type_of% @OMA.S_mo_499780.main := by
  intro n hn
  have hdist : ∀ p q : MetricCone n,
      dist (coneToEuclid n p) (coneToEuclid n q) = coneDist n p q := by
    intro p q
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q =>
        change dist (p.2.1 • p.1.1) (q.2.1 • q.1.1) = coneDistRaw p q
        unfold coneDistRaw
        have hcs : |@inner ℝ _ _ p.1.1 q.1.1| ≤ 1 := by
          have h1 := abs_real_inner_le_norm p.1.1 q.1.1
          rw [p.1.2, q.1.2, mul_one] at h1
          exact h1
        have hcos : Real.cos (Real.arccos (@inner ℝ _ _ p.1.1 q.1.1)) =
            @inner ℝ _ _ p.1.1 q.1.1 :=
          Real.cos_arccos (neg_le_of_abs_le hcs) (le_of_abs_le hcs)
        rw [hcos, dist_eq_norm]
        have hsq : ‖p.2.1 • p.1.1 - q.2.1 • q.1.1‖ ^ 2 =
            p.2.1 ^ 2 + q.2.1 ^ 2 - 2 * p.2.1 * q.2.1 * @inner ℝ _ _ p.1.1 q.1.1 := by
          rw [norm_sub_sq_real, norm_smul, norm_smul, p.1.2, q.1.2, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
            inner_smul_left, inner_smul_right]
          simp only [conj_trivial]
          ring
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨⟨?_, ?_⟩, hdist⟩
  · intro p q heq
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q =>
        change p.2.1 • p.1.1 = q.2.1 • q.1.1 at heq
        have hnorm : p.2.1 = q.2.1 := by
          have h := congrArg norm heq
          rw [norm_smul, norm_smul, p.1.2, q.1.2, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg p.2.2, abs_of_nonneg q.2.2] at h
          exact h
        apply Quotient.sound
        by_cases ha : p.2.1 = 0
        · exact Or.inr ⟨ha, hnorm.symm.trans ha⟩
        · left
          have hx : p.1.1 = q.1.1 := by
            rw [← hnorm] at heq
            exact smul_right_injective _ ha heq
          exact Prod.ext (Subtype.ext hx) (Subtype.ext hnorm)
  · intro v
    by_cases hv : v = 0
    · let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
      have he0 : ‖e0‖ = 1 := by
        simp [e0, EuclideanSpace.norm_single]
      refine ⟨Quotient.mk (coneSetoid n) (⟨e0, he0⟩, ⟨0, le_rfl⟩), ?_⟩
      change (0 : ℝ) • e0 = v
      rw [zero_smul, hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnv]
        exact inv_mul_cancel₀ hnv.ne'
      refine ⟨Quotient.mk (coneSetoid n) (⟨‖v‖⁻¹ • v, hu⟩, ⟨‖v‖, norm_nonneg v⟩), ?_⟩
      change ‖v‖ • (‖v‖⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
