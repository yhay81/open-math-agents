import OMAStatements.S_mo_451151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451151.main := by
  dsimp only
  have hpoch1 : ∀ n : ℕ, ∏ k ∈ Finset.range n, ((1 : ℂ) + (k : ℂ)) = (n.factorial : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  have hpoch2 : ∀ n : ℕ, ∏ k ∈ Finset.range n, ((2 : ℂ) + (k : ℂ)) = ((n + 1).factorial : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have hfac : (n + 1 + 1).factorial = (n + 1 + 1) * (n + 1).factorial := Nat.factorial_succ (n + 1)
      rw [hfac]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · intro α hα n
    refine Finset.prod_ne_zero_iff.mpr fun k _ hk ↦ ?_
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · intro z
    simp_rw [hpoch1]
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq
  · intro z
    simp_rw [hpoch2]
    have hsum : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp z
    have hshift : HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1).factorial : ℂ)) (Complex.exp z - 1) := by
      have h := (hasSum_nat_add_iff' 1).mpr hsum
      simpa [Finset.sum_range_one] using h
    rw [← tsum_mul_left]
    have heq : (fun n : ℕ ↦ z * (z ^ n / ((n + 1).factorial : ℂ))) =
        (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1).factorial : ℂ)) := by
      funext n; rw [pow_succ']; ring
    rw [heq]
    exact hshift.tsum_eq
