import OMAStatements.S_mo_407448
import Mathlib

open OMA.S_mo_407448 Polynomial Filter Topology

private lemma qInt_mul_X_sub_one (n : ℕ) : (X - 1) * qInt n = X ^ n - 1 := by
  induction n with
  | zero => simp [qInt]
  | succ n ih =>
    simp only [qInt, Finset.sum_range_succ, mul_add]
    have hih : (X - 1) * ∑ i ∈ Finset.range n, (X : Polynomial ℤ) ^ i = X ^ n - 1 := ih
    rw [hih]
    ring

private lemma qInt_eval_one (n : ℕ) : (qInt n).eval 1 = (n : ℤ) := by
  simp [qInt, Polynomial.eval_finsetSum]

private lemma qInt_add (a b : ℕ) : qInt (a + b) = qInt a + X ^ a * qInt b := by
  induction b with
  | zero => simp [qInt]
  | succ b ih =>
    have hsum : qInt (a + (b + 1)) = qInt (a + b) + X ^ (a + b) := by
      simp [qInt, Finset.sum_range_succ, ← add_assoc]
    have hb : qInt (b + 1) = qInt b + X ^ b := by
      simp [qInt, Finset.sum_range_succ]
    rw [hsum, hb, ih]
    ring

private lemma qFact_eval_one (n : ℕ) : (qFact n).eval 1 = (n.factorial : ℤ) := by
  induction n with
  | zero => simp [qFact]
  | succ n ih =>
    simp only [qFact, Finset.prod_range_succ, Polynomial.eval_mul]
    rw [show (∏ k ∈ Finset.range n, qInt (k + 1)).eval 1 = (n.factorial : ℤ) from ih,
      qInt_eval_one, Nat.factorial_succ]
    push_cast
    ring

private lemma qFact_ne_zero (n : ℕ) : qFact n ≠ 0 := by
  intro h
  have h1 : (qFact n).eval 1 = 0 := by rw [h, Polynomial.eval_zero]
  rw [qFact_eval_one] at h1
  have hpos : 0 < n.factorial := Nat.factorial_pos n
  omega

private lemma qBinom_eval_one (n k : ℕ) : (qBinom n k).eval 1 = (Nat.choose n k : ℤ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qBinom]
    | succ k => simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom]
    | succ k =>
      simp only [qBinom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, one_pow, one_mul, Nat.choose_succ_succ]
      rw [ih k, ih (k + 1)]
      push_cast
      ring

private lemma qBinom_mul_qFact (n k : ℕ) (hk : k ≤ n) :
    qBinom n k * qFact k * qFact (n - k) = qFact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst this
    simp [qBinom, qFact]
  | succ n ih =>
    cases k with
    | zero =>
      simp [qBinom, qFact]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        have hzero : qBinom k (k + 1) = 0 := by
          have hzero2 : ∀ a b : ℕ, a < b → qBinom a b = 0 := by
            intro a
            induction a with
            | zero =>
              intro b hb
              cases b with
              | zero => omega
              | succ b => rfl
            | succ a iha =>
              intro b hb
              cases b with
              | zero => omega
              | succ b =>
                change qBinom a b + X ^ (b + 1) * qBinom a (b + 1) = 0
                rw [iha b (by omega), iha (b + 1) (by omega)]
                ring
          exact hzero2 k (k + 1) (by omega)
        have h1 : qBinom (k + 1) (k + 1) = qBinom k k + X ^ (k + 1) * qBinom k (k + 1) := rfl
        rw [h1, hzero, mul_zero, add_zero, Nat.sub_self]
        have hnn := ih k le_rfl
        simp only [Nat.sub_self] at hnn
        have hq0 : qFact 0 = 1 := by simp [qFact]
        rw [hq0, mul_one] at hnn ⊢
        have hkk : qBinom k k = 1 := mul_right_cancel₀ (qFact_ne_zero k) (hnn.trans (one_mul _).symm)
        rw [hkk, one_mul]
      · have hle : k + 1 ≤ n := by omega
        have hle0 : k ≤ n := by omega
        have ih1 := ih k hle0
        have ih2 := ih (k + 1) hle
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub2]
        have hf_k : qFact (k + 1) = qFact k * qInt (k + 1) := by
          simp [qFact, Finset.prod_range_succ]
        have hf_nk : qFact (n - k) = qFact (n - (k + 1)) * qInt (n - k) := by
          unfold qFact
          rw [hsub1, Finset.prod_range_succ]
        have hf_n : qFact (n + 1) = qFact n * qInt (n + 1) := by
          simp [qFact, Finset.prod_range_succ]
        have hqadd : qInt (n + 1) = qInt (k + 1) + X ^ (k + 1) * qInt (n - k) := by
          have : n + 1 = (k + 1) + (n - k) := by omega
          conv_lhs => rw [this]
          exact qInt_add (k + 1) (n - k)
        have hrec : qBinom (n + 1) (k + 1) = qBinom n k + X ^ (k + 1) * qBinom n (k + 1) := rfl
        calc
          qBinom (n + 1) (k + 1) * qFact (k + 1) * qFact (n - k)
              = (qBinom n k * qFact k * qFact (n - k)) * qInt (k + 1) +
                X ^ (k + 1) * ((qBinom n (k + 1) * qFact (k + 1) * qFact (n - (k + 1))) *
                  qInt (n - k)) := by
                rw [hrec, add_mul, add_mul]
                congr 1
                · rw [hf_k]; ring
                · rw [hf_nk]; ring
          _ = qFact n * qInt (k + 1) + X ^ (k + 1) * (qFact n * qInt (n - k)) := by
                rw [ih1, ih2]
          _ = qFact n * (qInt (k + 1) + X ^ (k + 1) * qInt (n - k)) := by ring
          _ = qFact n * qInt (n + 1) := by rw [← hqadd]
          _ = qFact (n + 1) := hf_n.symm

private lemma tendsto_qInt (n : ℕ) :
    Tendsto (fun q : ℝ => (q ^ n - 1) / (q - 1)) (𝓝[≠] 1) (𝓝 (n : ℝ)) := by
  have hev : (fun q : ℝ => (q ^ n - 1) / (q - 1)) =ᶠ[𝓝[≠] 1]
      (fun q : ℝ => ∑ i ∈ Finset.range n, q ^ i) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    have hgeom : (q - 1) * ∑ i ∈ Finset.range n, q ^ i = q ^ n - 1 := by
      have := congrArg (Polynomial.eval₂ (Int.castRingHom ℝ) q) (qInt_mul_X_sub_one n)
      simpa [qInt, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] using this
    exact (div_eq_iff hsub).mpr (by rw [mul_comm, hgeom])
  rw [tendsto_congr' hev]
  have hcont : Continuous (fun q : ℝ => ∑ i ∈ Finset.range n, q ^ i) := by fun_prop
  have ht : Tendsto (fun q : ℝ => ∑ i ∈ Finset.range n, q ^ i) (𝓝[≠] 1)
      (𝓝 (∑ i ∈ Finset.range n, (1 : ℝ) ^ i)) :=
    (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa [Finset.sum_const, Finset.card_range] using ht

theorem OMA.solution : type_of% @OMA.S_mo_407448.main := by
  refine ⟨qInt_mul_X_sub_one, qInt_eval_one, tendsto_qInt, qFact_eval_one, ?_, ?_,
    qBinom_eval_one, qBinom_mul_qFact, ?_⟩
  · intro n
    simp [glOrderNorm, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, qFact_eval_one]
  · intro n
    have h1 : Tendsto (fun q : ℝ => q ^ (n * (n - 1) / 2)) (𝓝[≠] 1) (𝓝 (1 : ℝ)) := by
      have hcont : Continuous (fun q : ℝ => q ^ (n * (n - 1) / 2)) := by fun_prop
      simpa using hcont.continuousAt (x := (1 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto
        (fun q : ℝ => ∏ k ∈ Finset.range n, (q ^ (k + 1) - 1) / (q - 1))
        (𝓝[≠] 1) (𝓝 (∏ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ))) :=
      tendsto_finsetProd _ fun k _ => tendsto_qInt (k + 1)
    have hprod : ∏ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
      clear h1 h2
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
        push_cast
        ring
    rw [hprod] at h2
    simpa using h1.mul h2
  · intro n k hk
    have h1 := qBinom_mul_qFact n (n - k) (Nat.sub_le n k)
    have h2 := qBinom_mul_qFact n k hk
    have hsub : n - (n - k) = k := Nat.sub_sub_self hk
    rw [hsub] at h1
    have h1' : qBinom n (n - k) * (qFact k * qFact (n - k)) = qFact n := by
      rw [← h1]; ring
    have h2' : qBinom n k * (qFact k * qFact (n - k)) = qFact n := by
      rw [← h2]; ring
    have hne : qFact k * qFact (n - k) ≠ 0 := mul_ne_zero (qFact_ne_zero k) (qFact_ne_zero (n - k))
    exact mul_right_cancel₀ hne (h1'.trans h2'.symm)
