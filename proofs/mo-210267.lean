import OMAStatements.S_mo_210267
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210267.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ X _ e₁ e₂
    have hfix_zpow : ∀ (e : G) (x : X), e • x = x → ∀ n : ℤ, (e ^ n) • x = x := by
      intro e x hx n
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, mul_smul, hx, ih]
      | pred k ih =>
        have hinv : e⁻¹ • x = x := by
          calc e⁻¹ • x = e⁻¹ • (e • x) := by rw [hx]
            _ = (e⁻¹ * e) • x := (mul_smul _ _ _).symm
            _ = x := by simp
        rw [zpow_sub_one, mul_smul, hinv, ih]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x
      simp only [OMA.S_mo_210267.fixedPair, Set.mem_ofPred_eq, MulAction.mem_fixedPoints]
      constructor
      · rintro ⟨h1, h2⟩ ⟨g, hg⟩
        change g • x = x
        induction hg using Subgroup.closure_induction with
        | mem y hy =>
          rcases hy with rfl | rfl
          · exact h1
          · exact h2
        | one => exact one_smul G x
        | mul y z _ _ ihy ihz => rw [mul_smul, ihz, ihy]
        | inv y _ ihy =>
          calc y⁻¹ • x = y⁻¹ • (y • x) := by rw [ihy]
            _ = (y⁻¹ * y) • x := (mul_smul _ _ _).symm
            _ = x := by simp
      · intro h
        exact ⟨h ⟨e₁, Subgroup.subset_closure (by simp)⟩,
               h ⟨e₂, Subgroup.subset_closure (by simp)⟩⟩
    · ext x
      simp only [OMA.S_mo_210267.fixedPair, Set.mem_ofPred_eq, Set.mem_inter_iff, MulAction.mem_fixedPoints]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
        · rcases Subgroup.mem_zpowers_iff.mp hg with ⟨n, rfl⟩
          exact hfix_zpow e₁ x h1 n
        · rcases Subgroup.mem_zpowers_iff.mp hg with ⟨n, rfl⟩
          exact hfix_zpow e₂ x h2 n
      · rintro ⟨h1, h2⟩
        exact ⟨h1 ⟨e₁, Subgroup.mem_zpowers e₁⟩, h2 ⟨e₂, Subgroup.mem_zpowers e₂⟩⟩
    · intro g x ⟨h1, h2⟩
      exact ⟨by rw [← mul_smul, mul_comm e₁ g, mul_smul, h1],
             by rw [← mul_smul, mul_comm e₂ g, mul_smul, h2]⟩
    · ext x
      simp [OMA.S_mo_210267.fixedPair]
  · refine ⟨fun m n z ↦ zpow_add z m n, fun n ↦ continuous_zpow n, ?_⟩
    intro m n hmn
    have hval := congrFun hmn (Circle.exp 1)
    have hcexp : ∀ k : ℤ, (Circle.exp 1) ^ k = Circle.exp (k : ℝ) := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ j ih =>
        rw [zpow_add_one, ih, ← Circle.exp_add]
        push_cast; rfl
      | pred j ih =>
        rw [zpow_sub_one, ih, ← Circle.exp_neg, ← Circle.exp_add]
        push_cast; ring_nf
    dsimp only at hval
    rw [hcexp m, hcexp n] at hval
    have hc : Complex.exp ((m : ℝ) * Complex.I) = Complex.exp ((n : ℝ) * Complex.I) := by
      have := congrArg (fun z : Circle ↦ (z : ℂ)) hval
      simpa [Circle.coe_exp] using this
    rw [Complex.exp_eq_exp_iff_exists_int] at hc
    rcases hc with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero,
      zero_add, sub_zero, Complex.intCast_im, Complex.intCast_re] at him
    have hpi : (m : ℝ) - (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      linarith
    by_contra hne
    have hmn_ne : (m : ℝ) - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hk_ne : k ≠ 0 := by
      intro hk0; subst hk0; simp at hpi; exact hmn_ne hpi
    have hrat : Real.pi = ((m : ℝ) - (n : ℝ)) / (2 * (k : ℝ)) := by
      have hk_r : (2 : ℝ) * (k : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk_ne)
      field_simp [hk_r]
      linarith
    exact irrational_pi ⟨((m - n : ℤ) : ℚ) / (2 * (k : ℚ)), by push_cast; exact hrat.symm⟩
  · intro M _
    exact ⟨TensorProduct.lid ℤ M, fun m ↦ one_smul ℤ m⟩
