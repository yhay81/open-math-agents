import OMAStatements.S_mo_437781
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Proof for MathOverflow 437781: telescoping `x^n - y^n = ∑_{k < n} x^k (x - y) y^{n-1-k}`
with exponential norm bounds `‖x‖, ‖y‖ ≤ exp(M / n)` yields `‖(g (t / n))^n - exp (t • a)‖
≤ C * t^2 * exp(M) / n → 0`.
Credit: @yhay81
-/

namespace OMA.P_mo_437781

private lemma pow_sub_pow_eq_sum {A : Type} [Ring A] (x y : A) :
    ∀ n : ℕ, x ^ n - y ^ n =
      ∑ k ∈ Finset.range n, x ^ k * (x - y) * y ^ (n - 1 - k)
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, pow_succ, pow_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have htail : (∑ k ∈ Finset.range n, x ^ k * (x - y) * y ^ (n - k)) =
          (∑ k ∈ Finset.range n, x ^ k * (x - y) * y ^ (n - 1 - k)) * y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have heq : n - k = (n - 1 - k) + 1 := by omega
        rw [heq, pow_succ]
        simp only [mul_assoc]
      rw [htail, ← pow_sub_pow_eq_sum x y n]
      noncomm_ring

private lemma norm_exp_le_real_exp {A : Type} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (z : A) :
    ‖NormedSpace.exp z‖ ≤ Real.exp ‖z‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsum : Summable (fun k : ℕ => ‖z‖ ^ k / (k.factorial : ℝ)) := by
    simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial ‖z‖
  have hle : ∀ k : ℕ, ‖((k.factorial : ℝ)⁻¹ : ℝ) • z ^ k‖ ≤ ‖z‖ ^ k / (k.factorial : ℝ) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_pow_le z k) (Nat.cast_nonneg _)
  have hnorm_sum : Summable (fun k : ℕ => ‖((k.factorial : ℝ)⁻¹ : ℝ) • z ^ k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hle hsum
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hle hsum)

end OMA.P_mo_437781

open Filter Topology OMA.P_mo_437781 in
theorem OMA.solution : type_of% @OMA.S_mo_437781.main := by
  intro A _ _ _ _ a g ⟨δ, hδ, C, hC, hbound⟩ t
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := |t| * ‖a‖ + C * t ^ 2
  have hM : 0 ≤ M := by positivity
  let K : ℝ := C * t ^ 2 * Real.exp M
  have hK : 0 ≤ K := by positivity
  obtain ⟨N1, hN1⟩ := exists_nat_gt (|t| / δ)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (K / ε)
  refine ⟨max 1 (max N1 N2), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have htn_le : |t / (n : ℝ)| ≤ δ := by
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    have hlt : |t| / δ < (n : ℝ) := lt_of_lt_of_le hN1 (Nat.cast_le.mpr hnN1)
    have := (div_lt_iff₀ hδ).mp hlt
    linarith
  let x : A := g (t / (n : ℝ))
  let y : A := NormedSpace.exp ((t / (n : ℝ)) • a)
  have hyn : y ^ n = NormedSpace.exp (t • a) := by
    haveI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    change (NormedSpace.exp ((t / (n : ℝ)) • a)) ^ n = NormedSpace.exp (t • a)
    rw [← NormedSpace.exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hn_pos.ne']
  have hxy : ‖x - y‖ ≤ C * t ^ 2 / (n : ℝ) ^ 2 := by
    have h := hbound (t / (n : ℝ)) htn_le
    rw [div_pow, ← mul_div_assoc] at h
    exact h
  have hy_norm : ‖y‖ ≤ Real.exp (|t| * ‖a‖ / (n : ℝ)) := by
    have h1 : ‖y‖ ≤ Real.exp ‖(t / (n : ℝ)) • a‖ := norm_exp_le_real_exp _
    have h2 : ‖(t / (n : ℝ)) • a‖ = |t| * ‖a‖ / (n : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, div_mul_eq_mul_div]
    rwa [h2] at h1
  have hy_le : ‖y‖ ≤ Real.exp (M / (n : ℝ)) := by
    refine hy_norm.trans (Real.exp_le_exp.mpr ?_)
    apply div_le_div_of_nonneg_right _ hn_pos.le
    dsimp [M]
    linarith [mul_nonneg hC (sq_nonneg t)]
  have hx_le : ‖x‖ ≤ Real.exp (M / (n : ℝ)) := by
    have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
      simpa [sub_add_cancel] using norm_add_le y (x - y)
    have hsq : C * t ^ 2 / (n : ℝ) ^ 2 ≤ C * t ^ 2 / (n : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) hn_pos
      nlinarith
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (|t| * ‖a‖ / (n : ℝ)) :=
      Real.one_le_exp (by positivity)
    have hadd : Real.exp (|t| * ‖a‖ / (n : ℝ)) + C * t ^ 2 / (n : ℝ) ≤
        Real.exp (|t| * ‖a‖ / (n : ℝ)) * (1 + C * t ^ 2 / (n : ℝ)) := by
      nlinarith [div_nonneg (mul_nonneg hC (sq_nonneg t)) hn_pos.le]
    have hone_add : 1 + C * t ^ 2 / (n : ℝ) ≤ Real.exp (C * t ^ 2 / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (C * t ^ 2 / (n : ℝ))]
    calc ‖x‖ ≤ ‖y‖ + ‖x - y‖ := htri
      _ ≤ Real.exp (|t| * ‖a‖ / (n : ℝ)) + C * t ^ 2 / (n : ℝ) := by linarith
      _ ≤ Real.exp (|t| * ‖a‖ / (n : ℝ)) * (1 + C * t ^ 2 / (n : ℝ)) := hadd
      _ ≤ Real.exp (|t| * ‖a‖ / (n : ℝ)) * Real.exp (C * t ^ 2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hone_add (Real.exp_pos _).le
      _ = Real.exp (M / (n : ℝ)) := by
          rw [← Real.exp_add, ← add_div]
  rw [dist_eq_norm, ← hyn, pow_sub_pow_eq_sum]
  have hsum_le : ‖∑ k ∈ Finset.range n, x ^ k * (x - y) * y ^ (n - 1 - k)‖ ≤
      ∑ k ∈ Finset.range n, ‖x ^ k * (x - y) * y ^ (n - 1 - k)‖ :=
    norm_sum_le _ _
  have hterm_le : ∀ k ∈ Finset.range n,
      ‖x ^ k * (x - y) * y ^ (n - 1 - k)‖ ≤ (C * t ^ 2 / (n : ℝ) ^ 2) * Real.exp M := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hxk : ‖x ^ k‖ ≤ Real.exp (M / (n : ℝ)) ^ k :=
      (norm_pow_le x k).trans (pow_le_pow_left₀ (norm_nonneg _) hx_le k)
    have hyk : ‖y ^ (n - 1 - k)‖ ≤ Real.exp (M / (n : ℝ)) ^ (n - 1 - k) :=
      (norm_pow_le y (n - 1 - k)).trans (pow_le_pow_left₀ (norm_nonneg _) hy_le (n - 1 - k))
    have hmul1 : ‖x ^ k * (x - y) * y ^ (n - 1 - k)‖ ≤
        ‖x ^ k‖ * ‖x - y‖ * ‖y ^ (n - 1 - k)‖ := by
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have hpow_eq : Real.exp (M / (n : ℝ)) ^ k * Real.exp (M / (n : ℝ)) ^ (n - 1 - k) =
        Real.exp (M / (n : ℝ)) ^ (n - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hpow_le : Real.exp (M / (n : ℝ)) ^ (n - 1) ≤ Real.exp M := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      calc ((n - 1 : ℕ) : ℝ) * (M / (n : ℝ))
          ≤ (n : ℝ) * (M / (n : ℝ)) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = M := mul_div_cancel₀ M hn_pos.ne'
    calc ‖x ^ k * (x - y) * y ^ (n - 1 - k)‖
        ≤ ‖x ^ k‖ * ‖x - y‖ * ‖y ^ (n - 1 - k)‖ := hmul1
      _ ≤ Real.exp (M / (n : ℝ)) ^ k * (C * t ^ 2 / (n : ℝ) ^ 2) *
            Real.exp (M / (n : ℝ)) ^ (n - 1 - k) := by
          gcongr
      _ = (C * t ^ 2 / (n : ℝ) ^ 2) *
            (Real.exp (M / (n : ℝ)) ^ k * Real.exp (M / (n : ℝ)) ^ (n - 1 - k)) := by ring
      _ = (C * t ^ 2 / (n : ℝ) ^ 2) * Real.exp (M / (n : ℝ)) ^ (n - 1) := by rw [hpow_eq]
      _ ≤ (C * t ^ 2 / (n : ℝ) ^ 2) * Real.exp M := by
          gcongr
  have htotal : ‖∑ k ∈ Finset.range n, x ^ k * (x - y) * y ^ (n - 1 - k)‖ ≤ K / (n : ℝ) := by
    calc ‖∑ k ∈ Finset.range n, x ^ k * (x - y) * y ^ (n - 1 - k)‖
        ≤ ∑ k ∈ Finset.range n, ‖x ^ k * (x - y) * y ^ (n - 1 - k)‖ := hsum_le
      _ ≤ ∑ _k ∈ Finset.range n, (C * t ^ 2 / (n : ℝ) ^ 2) * Real.exp M :=
          Finset.sum_le_sum hterm_le
      _ = (n : ℝ) * ((C * t ^ 2 / (n : ℝ) ^ 2) * Real.exp M) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = K / (n : ℝ) := by
          dsimp [K]
          field_simp [hn_pos.ne']
  have hKε : K / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hlt : K / ε < (n : ℝ) := lt_of_lt_of_le hN2 (Nat.cast_le.mpr hnN2)
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  exact lt_of_le_of_lt htotal hKε
