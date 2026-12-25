import OMAStatements.S_mo_97015
import Mathlib

namespace OMA.P_mo_97015

open OMA.S_mo_97015

lemma adOp_iter {R : Type u} [Ring R] (n : ℕ) (x y : R) :
    (adOp x)^[n] y = ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) • (x ^ (n - k) * y * x ^ k) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [adOp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
    have hL : ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) • (x * (x ^ (n - k) * y * x ^ k)) =
        ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) • (x ^ (n + 1 - k) * y * x ^ k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']; simp only [mul_assoc]
    have hR : ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) • (x ^ (n - k) * y * x ^ k * x) =
        ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) • (x ^ (n + 1 - (k + 1)) * y * x ^ (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show n + 1 - (k + 1) = n - k by omega, pow_succ, mul_assoc]
    rw [hL, hR]
    rw [Finset.sum_range_succ' (f := fun k => ((-1 : ℤ) ^ k * (Nat.choose (n + 1) k : ℤ)) • (x ^ (n + 1 - k) * y * x ^ k)),
      Finset.sum_range_succ (f := fun k => ((-1 : ℤ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℤ)) • (x ^ (n + 1 - (k + 1)) * y * x ^ (k + 1)))]
    rw [Finset.sum_range_succ' (f := fun k => ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) • (x ^ (n + 1 - k) * y * x ^ k)),
      Finset.sum_range_succ (f := fun k => ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) • (x ^ (n + 1 - (k + 1)) * y * x ^ (k + 1)))]
    simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, one_mul, Nat.cast_one, one_smul,
      Nat.sub_zero, Nat.sub_self, mul_one]
    have hmid :
        (∑ k ∈ Finset.range n, ((-1 : ℤ) ^ (k + 1) * (Nat.choose n (k + 1) : ℤ)) • (x ^ (n + 1 - (k + 1)) * y * x ^ (k + 1))) -
        (∑ k ∈ Finset.range n, ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) • (x ^ (n + 1 - (k + 1)) * y * x ^ (k + 1))) =
        ∑ k ∈ Finset.range n, ((-1 : ℤ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℤ)) • (x ^ (n + 1 - (k + 1)) * y * x ^ (k + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_smul, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      congr 1; ring
    have hlast : -((-1 : ℤ) ^ n • (y * x ^ (n + 1))) = (-1 : ℤ) ^ (n + 1) • (y * x ^ (n + 1)) := by
      rw [← neg_smul, show -((-1 : ℤ) ^ n) = (-1 : ℤ) ^ (n + 1) by rw [pow_succ]; ring]
    calc (∑ k ∈ Finset.range n, ((-1 : ℤ) ^ (k + 1) * (Nat.choose n (k + 1) : ℤ)) • (x ^ (n + 1 - (k + 1)) * y * x ^ (k + 1)) +
            x ^ (n + 1) * y) -
          (∑ k ∈ Finset.range n, ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) • (x ^ (n + 1 - (k + 1)) * y * x ^ (k + 1)) +
            (-1 : ℤ) ^ n • (y * x ^ (n + 1)))
        = ((∑ k ∈ Finset.range n, ((-1 : ℤ) ^ (k + 1) * (Nat.choose n (k + 1) : ℤ)) • (x ^ (n + 1 - (k + 1)) * y * x ^ (k + 1))) -
            (∑ k ∈ Finset.range n, ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) • (x ^ (n + 1 - (k + 1)) * y * x ^ (k + 1)))) +
            (-((-1 : ℤ) ^ n • (y * x ^ (n + 1)))) + x ^ (n + 1) * y := by abel
      _ = ∑ k ∈ Finset.range n, ((-1 : ℤ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℤ)) • (x ^ (n + 1 - (k + 1)) * y * x ^ (k + 1)) +
            (-1 : ℤ) ^ (n + 1) • (y * x ^ (n + 1)) + x ^ (n + 1) * y := by rw [hmid, hlast]

end OMA.P_mo_97015

open OMA.P_mo_97015 OMA.S_mo_97015 in
theorem OMA.solution : type_of% @OMA.S_mo_97015.main := by
  intro R _ p hp _ a b c x y i j k
  have hksym : ksign i j = ksign j i := by unfold ksign; rw [mul_comm]
  have hksq : ksign i j * ksign i j = 1 := by
    unfold ksign; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hkadd : ksign i (j + k) = ksign i j * ksign i k := by
    unfold ksign; rw [mul_add, pow_add]
  have hkadd' : ksign (i + j) k = ksign i k * ksign j k := by
    unfold ksign; rw [add_mul, pow_add]
  refine ⟨⟨hksym, hksq, hkadd⟩, ?_, ?_, ?_, ?_⟩
  · unfold gcomm
    rw [show ksign j i = ksign i j from hksym.symm, smul_sub, smul_smul, hksq, one_smul]
    abel
  · unfold gcomm
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
      hkadd, hkadd', mul_assoc]
    have hji : ksign j (i + k) = ksign i j * ksign j k := by
      unfold ksign; rw [mul_add, pow_add]; rw [mul_comm j i]
    rw [hji]
    have hA : ksign i k * (ksign j k * ksign i j) = ksign i j * ksign i k * ksign j k := by ring
    have hB : ksign i j * (ksign i j * ksign j k) = ksign j k := by rw [← mul_assoc, hksq, one_mul]
    have hC : ksign i j * (ksign i j * ksign j k * ksign i k) = ksign i k * ksign j k := by
      have : ksign i j * (ksign i j * ksign j k * ksign i k) = (ksign i j * ksign i j) * (ksign i k * ksign j k) := by ring
      rw [this, hksq, one_mul]
    simp only [hA, hB, hC, ← mul_assoc (ksign i j) (ksign i k) (ksign j k)]
    abel
  · unfold gcomm
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, hkadd]
    simp only [mul_assoc]
    abel
  · rw [adOp_iter p x y, Finset.sum_range_succ]
    have hhead : ∑ m ∈ Finset.range p,
        ((-1 : ℤ) ^ m * (Nat.choose p m : ℤ)) • (x ^ (p - m) * y * x ^ m) = x ^ p * y := by
      have hpeq : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
      rw [← hpeq, Finset.sum_range_succ', hpeq]
      have h0 : ∑ m ∈ Finset.range (p - 1),
          ((-1 : ℤ) ^ (m + 1) * (Nat.choose p (m + 1) : ℤ)) • (x ^ (p - (m + 1)) * y * x ^ (m + 1)) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm
        have hdvd : p ∣ Nat.choose p (m + 1) := hp.dvd_choose_self (by omega) (by omega)
        have hz : ((Nat.choose p (m + 1) : ℤ) : R) = 0 := by
          rw [Int.cast_natCast]; exact (CharP.cast_eq_zero_iff R p _).mpr hdvd
        rw [zsmul_eq_mul, Int.cast_mul, hz, mul_zero, zero_mul]
      rw [h0, zero_add]
      simp
    have htail : ((-1 : ℤ) ^ p * (Nat.choose p p : ℤ)) • (x ^ (p - p) * y * x ^ p) = -(y * x ^ p) := by
      simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, one_mul]
      rcases hp.eq_two_or_odd with rfl | hodd
      · simp only [show (-1 : ℤ) ^ 2 = 1 by norm_num, one_smul]
        have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
        exact eq_neg_of_add_eq_zero_left (by rw [← two_mul, h2, zero_mul])
      · rw [Odd.neg_one_pow (Nat.odd_iff.mpr hodd), neg_one_smul]
    rw [hhead, htail, ← sub_eq_add_neg]
    rfl
