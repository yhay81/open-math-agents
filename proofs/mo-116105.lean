import OMAStatements.S_mo_116105
import Mathlib

open OMA.S_mo_116105 Matrix

private lemma monodromyMat_pow {K : Type} [Field K] (r k : ℕ) :
    (monodromyMat (K := K) r) ^ k =
      of fun i j : Fin r => if i.val + k = j.val then 1 else 0 := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, monodromyMat, Matrix.of_apply]
    by_cases h : i.val + (k + 1) = j.val
    · rw [if_pos h]
      let m : Fin r := ⟨i.val + k, by omega⟩
      rw [Finset.sum_eq_single m]
      · rw [if_pos (rfl : i.val + k = m.val), if_pos (by dsimp [m]; omega), one_mul]
      · intro l _ hne
        have : i.val + k ≠ l.val := fun he => hne (Fin.ext he.symm)
        simp [this]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases h1 : i.val + k = l.val
      · have h2 : l.val + 1 ≠ j.val := by omega
        simp [h1, h2]
      · simp [h1]

private lemma frobDiag_sq {K : Type} [Field K] (r : ℕ) (α q : K) :
    (frobDiag r α q) ^ 2 = diagonal (fun j : Fin r => α ^ 2 * (q⁻¹) ^ (2 * (j : ℕ))) := by
  rw [sq, frobDiag, Matrix.diagonal_mul_diagonal]
  congr 1; funext j
  rw [two_mul, pow_add]; ring

theorem OMA.solution : type_of% @OMA.S_mo_116105.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ r α q hq
    constructor
    · ext i j
      simp only [monodromyMat, frobDiag, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      by_cases h : i.val + 1 = j.val
      · rw [if_pos h, one_mul, mul_one, ← h, pow_succ]; ring
      · rw [if_neg h]; simp
    · rw [monodromyMat_pow]
      ext i j
      simp only [Matrix.of_apply, Matrix.zero_apply]
      rw [if_neg (by omega)]
  · intro K _ r α q v
    constructor
    · constructor
      · intro h0 j hj
        have hi := congr_fun h0 ⟨j.val - 1, by omega⟩
        simp only [Matrix.mulVec, dotProduct, monodromyMat, Matrix.of_apply, Pi.zero_apply] at hi
        rw [Finset.sum_eq_single j] at hi
        · simpa [show j.val - 1 + 1 = j.val by omega] using hi
        · intro l _ hne
          have : j.val - 1 + 1 ≠ l.val := fun he => hne (Fin.ext (by omega))
          simp [this]
        · intro hj'; exact (hj' (Finset.mem_univ j)).elim
      · intro hv
        funext i
        simp only [Matrix.mulVec, dotProduct, monodromyMat, Matrix.of_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h : i.val + 1 = j.val
        · rw [if_pos h, one_mul, hv j (by omega)]
        · simp [h]
    · intro hr h0
      have hv : ∀ j : Fin r, 1 ≤ j.val → v j = 0 := by
        intro j hj
        have hi := congr_fun h0 ⟨j.val - 1, by omega⟩
        simp only [Matrix.mulVec, dotProduct, monodromyMat, Matrix.of_apply, Pi.zero_apply] at hi
        rw [Finset.sum_eq_single j] at hi
        · simpa [show j.val - 1 + 1 = j.val by omega] using hi
        · intro l _ hne
          have : j.val - 1 + 1 ≠ l.val := fun he => hne (Fin.ext (by omega))
          simp [this]
        · intro hj'; exact (hj' (Finset.mem_univ j)).elim
      funext i
      simp only [Matrix.mulVec, dotProduct, frobDiag, Matrix.diagonal_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · by_cases hi : i.val = 0
        · simp [hi]
        · simp [hv i (by omega)]
      · intro j _ hne; simp [hne.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro K _ r α q T hr
    have hdet : (1 - T • frobDiag r α q).det = ∏ j : Fin r, (1 - T * α * (q⁻¹) ^ (j : ℕ)) := by
      have heq : 1 - T • frobDiag r α q =
          diagonal (fun j : Fin r => 1 - T * α * (q⁻¹) ^ (j : ℕ)) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, frobDiag,
          Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [heq, Matrix.det_diagonal]
    refine ⟨hdet, ?_⟩
    rw [hdet]
    let j0 : Fin r := ⟨0, hr⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin r => 1 - T * α * (q⁻¹) ^ (j : ℕ))
      (Finset.mem_univ j0)]
    have h0 : 1 - T * α * (q⁻¹) ^ (j0 : ℕ) = 1 - T * α := by simp [j0]
    rw [h0]
    congr 1
    refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj
      have hne : j ≠ j0 := Finset.ne_of_mem_erase hj
      have hpos : 1 ≤ j.val := by
        have : j.val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      exact Finset.mem_Ico.mpr ⟨hpos, j.isLt⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
      refine ⟨⟨n, h2⟩, Finset.mem_erase.mpr ⟨fun he => by
        have := congr_arg Fin.val he; simp [j0] at this; omega, Finset.mem_univ _⟩, rfl⟩
    · intro j _; rfl
  · intro K _ r α q T hq
    constructor
    · rw [frobDiag_sq]
      ext i j
      simp only [monodromyMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply]
      by_cases h : i.val + 1 = j.val
      · rw [if_pos h, one_mul, mul_one, ← h, show 2 * (i.val + 1) = 2 * i.val + 2 by omega,
          pow_add, sq]; ring
      · rw [if_neg h]; simp
    · rw [frobDiag_sq]
      have heq : 1 - T • diagonal (fun j : Fin r => α ^ 2 * (q⁻¹) ^ (2 * (j : ℕ))) =
          diagonal (fun j : Fin r => 1 - T * α ^ 2 * (q⁻¹) ^ (2 * (j : ℕ))) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          smul_eq_mul]
        split_ifs <;> ring
      rw [heq, Matrix.det_diagonal]
