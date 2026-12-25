import OMAStatements.S_mo_213076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_213076.main := by
  intro k n hkn
  open Polynomial in
  have hfac :
      (∑ i ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (n - k + 1),
          C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * ((n - k).choose r : ℂ)) * X ^ (2 * i) * X ^ r :
          Polynomial ℂ) =
        (∑ i ∈ Finset.range (k + 1), C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i)) *
        (∑ r ∈ Finset.range (n - k + 1), C (((n - k).choose r : ℂ)) * X ^ r) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_mul]
    ring
  rw [hfac]
  have h2 : (∑ r ∈ Finset.range (n - k + 1), C (((n - k).choose r : ℂ)) * X ^ r : Polynomial ℂ) =
      (1 + X) ^ (n - k) := by
    rw [add_comm (1 : Polynomial ℂ) X, add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [one_pow, mul_one, map_natCast]
    ring
  have h1 : (∑ i ∈ Finset.range (k + 1), C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i) :
        Polynomial ℂ) =
      C (1 / 2 : ℂ) * ((1 + C Complex.I * X) ^ k + (1 - C Complex.I * X) ^ k) := by
    have ha : (1 + C Complex.I * X : Polynomial ℂ) ^ k =
        ∑ m ∈ Finset.range (k + 1), (C Complex.I * X) ^ m * (k.choose m : Polynomial ℂ) := by
      rw [add_comm (1 : Polynomial ℂ), add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp
    have hb : (1 - C Complex.I * X : Polynomial ℂ) ^ k =
        ∑ m ∈ Finset.range (k + 1), (-(C Complex.I * X)) ^ m * (k.choose m : Polynomial ℂ) := by
      rw [sub_eq_add_neg, add_comm (1 : Polynomial ℂ), add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp
    rw [ha, hb, ← Finset.sum_add_distrib, Finset.mul_sum]
    have heven : ∀ m ∈ Finset.range (k + 1),
        C (1 / 2 : ℂ) * ((C Complex.I * X) ^ m * (k.choose m : Polynomial ℂ) +
          (-(C Complex.I * X)) ^ m * (k.choose m : Polynomial ℂ)) =
        if Even m then C ((-1 : ℂ) ^ (m / 2) * (k.choose m : ℂ)) * X ^ m else 0 := by
      intro m _
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
      by_cases hm : Even m
      · rw [if_pos hm]
        obtain ⟨i, rfl⟩ := hm
        have hdiv : (i + i) / 2 = i := by omega
        have hi2 : i + i = 2 * i := by omega
        have hneg : (-1 : Polynomial ℂ) ^ (i + i) = 1 := by
          rw [hi2, pow_mul]; norm_num
        have hI : (C Complex.I : Polynomial ℂ) ^ (i + i) = C ((-1 : ℂ) ^ i) := by
          rw [hi2, pow_mul, ← map_pow, Complex.I_sq, ← map_pow]
        rw [hdiv, hneg, one_mul, hI, mul_pow, hI]
        rw [show (C ((-1 : ℂ) ^ i) * X ^ (i + i)) * (k.choose (i + i) : Polynomial ℂ) +
              (C ((-1 : ℂ) ^ i) * X ^ (i + i)) * (k.choose (i + i) : Polynomial ℂ) =
              C (2 : ℂ) * (C ((-1 : ℂ) ^ i * (k.choose (i + i) : ℂ)) * X ^ (i + i)) by
            simp only [map_mul, map_natCast, map_ofNat]; ring]
        rw [← mul_assoc, ← map_mul]
        norm_num
      · rw [if_neg hm]
        have hodd : Odd m := Nat.not_even_iff_odd.mp hm
        have hneg : (-1 : Polynomial ℂ) ^ m = -1 := hodd.neg_one_pow
        rw [hneg]
        ring
    rw [Finset.sum_congr rfl heven, ← Finset.sum_filter]
    have htrim :
        ∑ i ∈ Finset.range (k + 1), C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i) =
        ∑ i ∈ (Finset.range (k + 1)).filter (fun i => 2 * i < k + 1),
          C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
      simp only [Finset.mem_filter, hi, true_and, not_lt] at hni
      have hzero : k.choose (2 * i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hzero]
    rw [htrim]
    refine Finset.sum_bij (fun i _ => 2 * i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi.2, ⟨i, by omega⟩⟩
    · intro i1 _ i2 _ heq; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨i, rfl⟩ := hm.2
      exact ⟨i, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, by omega⟩, by omega⟩
    · intro i _
      have hdiv : 2 * i / 2 = i := by omega
      rw [hdiv]
  rw [h1, h2]
