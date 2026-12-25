import OMAStatements.S_mo_218496
import Mathlib

namespace OMA.P_mo_218496

open OMA.S_mo_218496

lemma nilpJ_pow_apply (r k : ℕ) (i j : Fin r) :
    (nilpJ r ^ k) i j = if i.val + k = j.val then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hterm : ∀ l : Fin r, (nilpJ r ^ k) i l * nilpJ r l j =
        if i.val + k = l.val ∧ l.val + 1 = j.val then 1 else 0 := fun l => by
      rw [ih l]
      unfold nilpJ
      simp only [Matrix.of_apply]
      split_ifs <;> simp_all
    simp_rw [hterm]
    by_cases h : i.val + (k + 1) = j.val
    · rw [if_pos h]
      let l₀ : Fin r := ⟨i.val + k, by omega⟩
      rw [Finset.sum_eq_single l₀]
      · simp [l₀, show i.val + k + 1 = j.val by omega]
      · intro l _ hl
        have : l.val ≠ i.val + k := fun heq => hl (Fin.ext heq)
        simp [Ne.symm this]
      · intro hn; exact absurd (Finset.mem_univ l₀) hn
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg]; intro ⟨h1, h2⟩; omega

end OMA.P_mo_218496

open OMA.P_mo_218496 OMA.S_mo_218496 in
theorem OMA.solution : type_of% @OMA.S_mo_218496.main := by
  intro K _ n r k a x q
  refine ⟨?_, ?_, ?_, ?_, nilpJ_pow_apply r k, ?_, ?_⟩
  · unfold toricMon
    rw [Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, _, hi⟩
      by_cases ha : a i = 0
      · rw [ha, pow_zero] at hi; exact absurd hi one_ne_zero
      · exact ⟨i, by omega, eq_zero_of_pow_eq_zero hi⟩
    · rintro ⟨i, ha, hx⟩
      exact ⟨i, Finset.mem_univ i, by rw [hx, zero_pow (by omega)]⟩
  · intro hall
    unfold toricMon
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero (a i) (hall i)
  · have hbin : (q - 1) ^ n = ∑ m ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ m * (Nat.choose n m : ℤ) * q ^ (n - m) := by
      have := add_pow (-1 : ℤ) q n
      rw [show (-1 : ℤ) + q = q - 1 by ring] at this
      rw [this]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hbin]
    have hsplit : ∑ m ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ m * (Nat.choose n m : ℤ) * q ^ (n - m) =
        q ^ n + ∑ m ∈ (Finset.range (n + 1)).filter (1 ≤ ·),
          (-1 : ℤ) ^ m * (Nat.choose n m : ℤ) * q ^ (n - m) := by
      have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]; omega
    rw [hsplit]
    have hneg : ∑ m ∈ (Finset.range (n + 1)).filter (1 ≤ ·),
        (-1 : ℤ) ^ m * (Nat.choose n m : ℤ) * q ^ (n - m) =
        -∑ m ∈ (Finset.range (n + 1)).filter (1 ≤ ·),
          (-1 : ℤ) ^ (m - 1) * (Nat.choose n m : ℤ) * q ^ (n - m) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_filter.mp hm).2
      have hpow : (-1 : ℤ) ^ m = -((-1 : ℤ) ^ (m - 1)) := by
        nth_rw 1 [show m = (m - 1) + 1 by omega]
        rw [pow_succ]; ring
      rw [hpow]; ring
    rw [hneg]; ring
  · intro hn
    exact ⟨by simp [zero_pow (by omega : n ≠ 0)], by simp [zero_pow (by omega : n ≠ 0)]⟩
  · ext i j
    rw [nilpJ_pow_apply, if_neg (by omega), Matrix.zero_apply]
  · intro hr h0
    have hent := congrArg (fun M : Matrix (Fin r) (Fin r) ℚ => M ⟨0, hr⟩ ⟨r - 1, by omega⟩) h0
    rw [nilpJ_pow_apply, if_pos (by dsimp only; omega), Matrix.zero_apply] at hent
    norm_num at hent
