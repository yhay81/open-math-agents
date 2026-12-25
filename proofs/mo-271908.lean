import OMAStatements.S_mo_271908
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271908.main := by
  intro K V _ _ _ T m hm hnil
  let N : Module.End K V := T - 1
  have hT_eq : T = 1 + N := by simp [N]
  have htel : ∀ r : ℕ, (1 + N) * (∑ j ∈ Finset.range r, (-N) ^ j) = 1 - (-N) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, pow_succ', neg_mul]
      abel
  have htel_l : ∀ r : ℕ, (∑ j ∈ Finset.range r, (-N) ^ j) * (1 + N) = 1 - (-N) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one, pow_succ, mul_neg]
      abel
  have hneg_nil : (-N) ^ m = 0 := by
    rw [neg_pow, hnil, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨∑ j ∈ Finset.range m, (-N) ^ j, ?_, ?_⟩
    · rw [hT_eq, htel m, hneg_nil, sub_zero]
    · rw [hT_eq, htel_l m, hneg_nil, sub_zero]
  · intro lam v hv hTv
    have hNv : ∀ k : ℕ, (N ^ k) v = (lam - 1) ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul]
        have h1 : N v = (lam - 1) • v := by
          change T v - v = (lam - 1) • v
          rw [hTv, sub_smul, one_smul]
        rw [h1, smul_smul, pow_succ]
    have h0 : (lam - 1) ^ m • v = 0 := by
      rw [← hNv m, hnil, LinearMap.zero_apply]
    have hpow0 : (lam - 1) ^ m = 0 := (smul_eq_zero.mp h0).resolve_right hv
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
  · intro k
    have hfac : ∀ r : ℕ, (T - 1) * (∑ j ∈ Finset.range r, T ^ j) = T ^ r - 1 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
        abel
    let Q : Module.End K V := ∑ j ∈ Finset.range k, T ^ j
    have hcomm : Commute (T - 1) Q := by
      change (T - 1) * Q = Q * (T - 1)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_mul, one_mul, mul_sub, mul_one, ← pow_succ', ← pow_succ]
    rw [← hfac k, hcomm.mul_pow, hnil, zero_mul]
