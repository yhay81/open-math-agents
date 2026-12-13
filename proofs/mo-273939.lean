import OMAStatements.S_mo_273939
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MO273939Proof

open ArithmeticFunction OMA.S_mo_273939

private lemma term_le_sigma_prime_pow {p k : ℕ} (hk : 1 ≤ k) :
    p ^ (k - 1) * (p + 1) ≤ ∑ j ∈ Finset.range (k + 1), p ^ j := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hsub : ({k - 1, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    rcases hj with rfl | rfl <;> omega
  have hne : k - 1 ≠ k := by omega
  have hsum_pair : ∑ j ∈ ({k - 1, k} : Finset ℕ), p ^ j = p ^ (k - 1) * (p + 1) := by
    rw [Finset.sum_pair hne]
    calc p ^ (k - 1) + p ^ k
        = p ^ (k - 1) + p ^ (k - 1 + 1) := by rw [hk1]
      _ = p ^ (k - 1) + p ^ (k - 1) * p := by rw [pow_succ]
      _ = p ^ (k - 1) * (p + 1) := by ring
  rw [← hsum_pair]
  exact Finset.sum_le_sum_of_subset hsub

private lemma term_lt_sigma_prime_pow {p k : ℕ} (hk : 2 ≤ k) :
    p ^ (k - 1) * (p + 1) < ∑ j ∈ Finset.range (k + 1), p ^ j := by
  have hk1 : k - 1 + 1 = k := by omega
  have hsub : ({0, k - 1, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    rcases hj with rfl | rfl | rfl <;> omega
  have h0_not : (0 : ℕ) ∉ ({k - 1, k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hne : k - 1 ≠ k := by omega
  have hsum3 : ∑ j ∈ ({0, k - 1, k} : Finset ℕ), p ^ j = 1 + p ^ (k - 1) * (p + 1) := by
    rw [Finset.sum_insert h0_not, Finset.sum_pair hne, pow_zero]
    have hpair : p ^ (k - 1) + p ^ k = p ^ (k - 1) * (p + 1) := by
      calc p ^ (k - 1) + p ^ k
          = p ^ (k - 1) + p ^ (k - 1 + 1) := by rw [hk1]
        _ = p ^ (k - 1) + p ^ (k - 1) * p := by rw [pow_succ]
        _ = p ^ (k - 1) * (p + 1) := by ring
    omega
  have hle : ∑ j ∈ ({0, k - 1, k} : Finset ℕ), p ^ j ≤ ∑ j ∈ Finset.range (k + 1), p ^ j :=
    Finset.sum_le_sum_of_subset hsub
  omega

private lemma sigma_one_eq_prod {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ hn]
  rw [Finsupp.prod_of_support_subset _ Finset.Subset.rfl _ (fun _ _ => by simp)]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [sigma_apply_prime_pow hp']
  simp

private lemma dedekindPsi_rat {n : ℕ} (hn : n ≠ 0) :
    (dedekindPsi n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + (p : ℚ)⁻¹) := by
  simp only [dedekindPsi, hn, ↓reduceIte, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one]
  have hfac : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p) := by
    have hnat : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn
    conv_lhs => rw [← hnat]
    push_cast
    rfl
  rw [hfac, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp'.ne_zero
  have hk : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hk1 : n.factorization p - 1 + 1 = n.factorization p := Nat.sub_add_cancel hk
  have hp1 : (p : ℚ) * (1 + (p : ℚ)⁻¹) = (p : ℚ) + 1 := by
    rw [mul_add, mul_one, mul_inv_cancel₀ hp0]
  calc (p : ℚ) ^ (n.factorization p - 1) * ((p : ℚ) + 1)
      = (p : ℚ) ^ (n.factorization p - 1) * (p : ℚ) * (1 + (p : ℚ)⁻¹) := by
        rw [mul_assoc, hp1]
    _ = (p : ℚ) ^ (n.factorization p - 1 + 1) * (1 + (p : ℚ)⁻¹) := by rw [pow_succ]
    _ = (p : ℚ) ^ (n.factorization p) * (1 + (p : ℚ)⁻¹) := by rw [hk1]

private lemma dedekindPsi_le_sigma (n : ℕ) : dedekindPsi n ≤ sigma 1 n := by
  by_cases hn : n = 0
  · simp [dedekindPsi, hn]
  · simp only [dedekindPsi, hn, ↓reduceIte]
    rw [sigma_one_eq_prod hn]
    refine Finset.prod_le_prod' (fun p hp => ?_)
    have hk : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    exact term_le_sigma_prime_pow hk

private lemma dedekindPsi_eq_sigma_iff {n : ℕ} (hn : n ≠ 0) :
    dedekindPsi n = sigma 1 n ↔ Squarefree n := by
  rw [Nat.squarefree_iff_factorization_le_one hn]
  simp only [dedekindPsi, hn, ↓reduceIte]
  rw [sigma_one_eq_prod hn]
  constructor
  · intro heq p
    by_cases hp : p ∈ n.primeFactors
    · by_contra hgt
      have hk2 : 2 ≤ n.factorization p := by omega
      have hlt' : ∏ q ∈ n.primeFactors, q ^ (n.factorization q - 1) * (q + 1) <
          ∏ q ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization q + 1), q ^ j := by
        rw [← Finset.mul_prod_erase _ _ hp, ← Finset.mul_prod_erase _ _ hp]
        have hlt_p := term_lt_sigma_prime_pow (p := p) hk2
        have hle_rest :
            ∏ q ∈ n.primeFactors.erase p, q ^ (n.factorization q - 1) * (q + 1) ≤
            ∏ q ∈ n.primeFactors.erase p, ∑ j ∈ Finset.range (n.factorization q + 1), q ^ j := by
          refine Finset.prod_le_prod' (fun q hq => ?_)
          have hq' := Finset.mem_of_mem_erase hq
          have hk : 1 ≤ n.factorization q :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
          exact term_le_sigma_prime_pow hk
        have hpos_rest :
            0 < ∏ q ∈ n.primeFactors.erase p, q ^ (n.factorization q - 1) * (q + 1) := by
          refine Finset.prod_pos (fun q hq => ?_)
          have hq' := Finset.mem_of_mem_erase hq
          exact mul_pos (pow_pos (Nat.prime_of_mem_primeFactors hq').pos _) (Nat.succ_pos _)
        exact Nat.mul_lt_mul_of_lt_of_le' hlt_p hle_rest hpos_rest
      omega
    · have h0 : n.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hp
      omega
  · intro hle
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hk1 : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hk_eq : n.factorization p = 1 := le_antisymm (hle p) hk1
    rw [hk_eq]
    simp [Finset.sum_range_succ, add_comm]

private theorem main_proof :
    (∀ n : ℕ, n ≠ 0 →
      (dedekindPsi n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + (p : ℚ)⁻¹)) ∧
    (∀ n : ℕ, dedekindPsi n ≤ sigma 1 n) ∧
    (∀ n : ℕ, n ≠ 0 → (dedekindPsi n = sigma 1 n ↔ Squarefree n)) :=
  ⟨fun _ hn => dedekindPsi_rat hn, dedekindPsi_le_sigma, fun _ hn => dedekindPsi_eq_sigma_iff hn⟩

end MO273939Proof

theorem OMA.solution : type_of% @OMA.S_mo_273939.main := MO273939Proof.main_proof
