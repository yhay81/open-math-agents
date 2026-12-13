import OMAStatements.S_mo_242645
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Ring.Subring.Basic

theorem OMA.solution : type_of% @OMA.S_mo_242645.main := by
  intro K _ O ϖ hϖO hϖ0 hϖinv n hn
  have hn0 : n ≠ 0 := by omega
  dsimp only
  let P : Matrix (Fin n) (Fin n) K :=
    fun i j => if i.val + 1 = j.val then 1 else if i.val + 1 = n ∧ j.val = 0 then ϖ else 0
  let Pinv : Matrix (Fin n) (Fin n) K :=
    fun i j => if j.val + 1 = i.val then 1 else if i.val = 0 ∧ j.val + 1 = n then ϖ⁻¹ else 0
  have hP1 : P * Pinv = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i.val + 1 = n
    · let r0 : Fin n := ⟨0, by omega⟩
      rw [Finset.sum_eq_single r0]
      · simp only [P, Pinv, r0]
        by_cases hj : i = j
        · subst hj
          have hne : ¬ (i.val + 1 = 0) := by omega
          simp [hne, hi, hn0, mul_inv_cancel₀ hϖ0]
        · have hj_ne : ¬ (j.val + 1 = n) := by
            intro h; exact hj (Fin.ext (by omega))
          have hne : ¬ (i.val + 1 = 0) := by omega
          simp [hne, hi, hj_ne, Matrix.one_apply_ne hj]
      · intro k _ hkr
        have hk0 : k.val ≠ 0 := fun h => hkr (Fin.ext h)
        have h1 : ¬ (i.val + 1 = k.val) := by have := k.isLt; omega
        simp [P, h1, hk0]
      · intro h; exact absurd (Finset.mem_univ r0) h
    · let r1 : Fin n := ⟨i.val + 1, by omega⟩
      rw [Finset.sum_eq_single r1]
      · simp only [P, Pinv, r1]
        by_cases hj : i = j
        · subst hj
          simp
        · have hne : ¬ (j.val + 1 = i.val + 1) := fun h => hj (Fin.ext (by omega))
          have hne0 : ¬ (i.val + 1 = 0) := by omega
          have hij_val : j.val ≠ i.val := fun h => hj (Fin.ext h.symm)
          simp [hne, hne0, hij_val, Matrix.one_apply_ne hj]
      · intro k _ hkr
        have h1 : ¬ (i.val + 1 = k.val) := fun h => hkr (Fin.ext h.symm)
        simp [P, h1, hi]
      · intro h; exact absurd (Finset.mem_univ r1) h
  have hP2 : Pinv * P = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i.val = 0
    · let r0 : Fin n := ⟨n - 1, by omega⟩
      rw [Finset.sum_eq_single r0]
      · simp only [P, Pinv, r0]
        by_cases hj : i = j
        · subst hj
          have h1 : ¬ (n - 1 + 1 = 0) := by omega
          have h2 : n - 1 + 1 = n := by omega
          simp [hi, h1, h2, hn0, inv_mul_cancel₀ hϖ0]
        · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext (by omega))
          have h1 : ¬ (n - 1 + 1 = j.val) := by have := j.isLt; omega
          have h2 : n - 1 + 1 = n := by omega
          have hnj : n ≠ j.val := by have := j.isLt; omega
          simp [hi, h1, h2, hnj, hj0, Matrix.one_apply_ne hj]
      · intro k _ hkr
        have hk1 : ¬ (k.val + 1 = n) := by
          intro h; exact hkr (Fin.ext (by change k.val = n - 1; omega))
        have hk0 : ¬ (k.val + 1 = i.val) := by omega
        simp [Pinv, hk0, hk1]
      · intro h; exact absurd (Finset.mem_univ r0) h
    · let r1 : Fin n := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single r1]
      · simp only [P, Pinv, r1]
        have hr1 : i.val - 1 + 1 = i.val := by omega
        by_cases hj : i = j
        · subst hj
          simp [hr1]
        · have hne : ¬ (i.val = j.val) := fun h => hj (Fin.ext h)
          have hne_n : ¬ (i.val = n) := by have := i.isLt; omega
          simp [hr1, hne, hne_n, Matrix.one_apply_ne hj]
      · intro k _ hkr
        have h1 : ¬ (k.val + 1 = i.val) := fun h => hkr (Fin.ext (by change k.val = i.val - 1; omega))
        simp [Pinv, h1, hi]
      · intro h; exact absurd (Finset.mem_univ r1) h
  let Pi : Matrix.GeneralLinearGroup (Fin n) K := ⟨P, Pinv, hP1, hP2⟩
  have hpow : ∀ k : ℕ, k ≤ n → ∀ i j : Fin n,
      (P ^ k) i j = if i.val + k = j.val then 1 else if i.val + k = j.val + n then ϖ else 0 := by
    intro k hk
    induction k with
    | zero =>
      intro i j
      simp only [pow_zero, add_zero]
      by_cases hij : i = j
      · subst hij; simp
      · have h1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have h2 : i.val ≠ j.val + n := by have := i.isLt; omega
        simp [Matrix.one_apply_ne hij, h1, h2]
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      by_cases hj0 : j.val = 0
      · let rlast : Fin n := ⟨n - 1, by omega⟩
        rw [Finset.sum_eq_single rlast]
        · rw [ih (by omega) i rlast]
          have hrl : rlast.val + 1 = n := by simp [rlast]; omega
          have hne1 : ¬ (rlast.val + 1 = j.val) := by omega
          simp only [P, hne1, if_false, hrl, hj0, and_self, if_true]
          have hne2 : ¬ (i.val + k = rlast.val + n) := by
            have := i.isLt; simp only [rlast]; omega
          have hne3 : ¬ (i.val + (k + 1) = 0) := by omega
          simp only [hne2, if_false, hne3]
          by_cases hcond : i.val + k = rlast.val
          · have hcond' : i.val + (k + 1) = n := by simp only [rlast] at hcond; omega
            simp [hcond, hcond', hn0]
          · have hcond' : ¬ (i.val + (k + 1) = n) := by simp only [rlast] at hcond; omega
            simp [hcond, hcond', hn0]
        · intro r _ hr
          have hr1 : ¬ (r.val + 1 = j.val) := by omega
          have hr2 : ¬ (r.val + 1 = n) := fun h => hr (Fin.ext (by simp [rlast]; omega))
          simp [P, hr1, hr2]
        · intro h; exact absurd (Finset.mem_univ rlast) h
      · let rprev : Fin n := ⟨j.val - 1, by omega⟩
        rw [Finset.sum_eq_single rprev]
        · rw [ih (by omega) i rprev]
          have hrp : rprev.val + 1 = j.val := by simp [rprev]; omega
          simp only [P, hrp, if_true, mul_one]
          have heq1 : (i.val + k = rprev.val) ↔ (i.val + (k + 1) = j.val) := by
            simp only [rprev]; omega
          have heq2 : (i.val + k = rprev.val + n) ↔ (i.val + (k + 1) = j.val + n) := by
            simp only [rprev]; omega
          simp only [heq1, heq2]
        · intro r _ hr
          have hr1 : ¬ (r.val + 1 = j.val) := fun h => hr (Fin.ext (by simp [rprev]; omega))
          simp [P, hr1, hj0]
        · intro h; exact absurd (Finset.mem_univ rprev) h
  have hPn : Pi.1 ^ n = ϖ • (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    change (P ^ n) i j = _
    rw [hpow n le_rfl i j, Matrix.smul_apply, smul_eq_mul]
    have h1 : ¬ (i.val + n = j.val) := by have := j.isLt; omega
    simp only [h1, if_false]
    by_cases hij : i = j
    · subst hij; simp
    · have h2 : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [h2, Matrix.one_apply_ne hij]
  have hconj_entry : ∀ (M : Matrix (Fin n) (Fin n) K) (i j : Fin n),
      (P * M * Pinv) i j =
        let i' : Fin n := if hi : i.val + 1 < n then ⟨i.val + 1, hi⟩ else ⟨0, by omega⟩
        let j' : Fin n := if hj : j.val + 1 < n then ⟨j.val + 1, hj⟩ else ⟨0, by omega⟩
        (if i.val + 1 < n then 1 else ϖ) * M i' j' * (if j.val + 1 < n then 1 else ϖ⁻¹) := by
    intro M i j
    dsimp only
    rw [Matrix.mul_apply]
    have hPM : ∀ k : Fin n, (P * M) i k =
        (if i.val + 1 < n then 1 else ϖ) *
          M (if hi : i.val + 1 < n then ⟨i.val + 1, hi⟩ else ⟨0, by omega⟩) k := by
      intro k
      rw [Matrix.mul_apply]
      by_cases hi : i.val + 1 < n
      · let r : Fin n := ⟨i.val + 1, hi⟩
        rw [Finset.sum_eq_single r]
        · simp [P, r, hi]
        · intro l _ hl
          have h1 : ¬ (i.val + 1 = l.val) := fun h => hl (Fin.ext h.symm)
          have h2 : ¬ (i.val + 1 = n) := by omega
          simp [P, h1, h2]
        · intro h; exact absurd (Finset.mem_univ r) h
      · let r : Fin n := ⟨0, by omega⟩
        rw [Finset.sum_eq_single r]
        · have hi' : i.val + 1 = n := by have := i.isLt; omega
          simp [P, r, hi, hi', hn0]
        · intro l _ hl
          have hl0 : l.val ≠ 0 := fun h => hl (Fin.ext h)
          have h1 : ¬ (i.val + 1 = l.val) := by have := l.isLt; omega
          simp [P, h1, hl0]
        · intro h; exact absurd (Finset.mem_univ r) h
    by_cases hj : j.val + 1 < n
    · let c : Fin n := ⟨j.val + 1, hj⟩
      rw [Finset.sum_eq_single c]
      · rw [hPM c]
        simp [Pinv, c, hj]
      · intro l _ hl
        have h1 : ¬ (j.val + 1 = l.val) := fun h => hl (Fin.ext h.symm)
        have h2 : ¬ (j.val + 1 = n) := by omega
        simp [Pinv, h1, h2]
      · intro h; exact absurd (Finset.mem_univ c) h
    · let c : Fin n := ⟨0, by omega⟩
      rw [Finset.sum_eq_single c]
      · rw [hPM c]
        have hj' : j.val + 1 = n := by have := j.isLt; omega
        simp [Pinv, c, hj, hj', hn0]
      · intro l _ hl
        have hl0 : l.val ≠ 0 := fun h => hl (Fin.ext h)
        have h1 : ¬ (j.val + 1 = l.val) := by have := l.isLt; omega
        simp [Pinv, h1, hl0]
      · intro h; exact absurd (Finset.mem_univ c) h
  have hconj_iw : ∀ (M : Matrix (Fin n) (Fin n) K),
      ((∀ i j : Fin n, M i j ∈ O) ∧ (∀ i j : Fin n, j < i → ∃ r ∈ O, M i j = ϖ * r)) →
      ((∀ i j : Fin n, (P * M * Pinv) i j ∈ O) ∧
       (∀ i j : Fin n, j < i → ∃ r ∈ O, (P * M * Pinv) i j = ϖ * r)) := by
    rintro M ⟨hMO, hMlow⟩
    constructor
    · intro i j
      rw [hconj_entry]
      by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
      · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, one_mul, mul_one]
        exact hMO _ _
      · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, one_mul]
        obtain ⟨r, hrO, hr⟩ := hMlow ⟨i.val + 1, hi⟩ ⟨0, by omega⟩ (show (0 : ℕ) < i.val + 1 by omega)
        rw [hr, mul_assoc, mul_comm r, ← mul_assoc, mul_inv_cancel₀ hϖ0, one_mul]
        exact hrO
      · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, mul_one]
        exact O.mul_mem hϖO (hMO _ _)
      · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
        rw [mul_assoc, mul_comm (M _ _), ← mul_assoc, mul_inv_cancel₀ hϖ0, one_mul]
        exact hMO _ _
    · intro i j hij
      rw [hconj_entry]
      have hj : j.val + 1 < n := by have := i.isLt; have := hij; omega
      by_cases hi : i.val + 1 < n
      · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, one_mul, mul_one]
        exact hMlow ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩ (show j.val + 1 < i.val + 1 by have := hij; omega)
      · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, mul_one]
        exact ⟨M ⟨0, by omega⟩ ⟨j.val + 1, hj⟩, hMO _ _, rfl⟩
  refine ⟨Pi, hPn, ?_, ?_⟩
  · rintro A ⟨hA, hAinv⟩
    constructor
    · exact hconj_iw A.1 hA
    · have hinv_eq : (Pi * A * Pi⁻¹)⁻¹.1 = P * A⁻¹.1 * Pinv := by
        simp [Pi, mul_assoc]
      rw [hinv_eq]
      exact hconj_iw A⁻¹.1 hAinv
  · rintro c A ⟨hA, hAinv⟩ hceq
    have hA00 : A.1 ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
      rw [← hceq, Matrix.smul_apply, smul_eq_mul]
      have h1 : ¬ ((0 : ℕ) + 1 = 0) := by omega
      have h2 : ¬ ((0 : ℕ) + 1 = n) := by omega
      simp [Pi, P, h1, h2]
    have hmul := congrFun (congrFun A.val_inv ⟨0, by omega⟩) ⟨0, by omega⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
    have hsum_mem : ∃ r ∈ O, (∑ k : Fin n, A.1 ⟨0, by omega⟩ k * A⁻¹.1 k ⟨0, by omega⟩) = ϖ * r := by
      have hterm : ∀ k : Fin n, ∃ r ∈ O, A.1 ⟨0, by omega⟩ k * A⁻¹.1 k ⟨0, by omega⟩ = ϖ * r := by
        intro k
        by_cases hk : k = ⟨0, by omega⟩
        · subst hk
          exact ⟨0, O.zero_mem, by rw [hA00, zero_mul, mul_zero]⟩
        · have hkpos : (⟨0, by omega⟩ : Fin n) < k := by
            show (0 : ℕ) < k.val
            have : k.val ≠ 0 := fun h => hk (Fin.ext h)
            omega
          obtain ⟨r, hrO, hr⟩ := hAinv.2 k ⟨0, by omega⟩ hkpos
          exact ⟨A.1 ⟨0, by omega⟩ k * r, O.mul_mem (hA.1 _ _) hrO, by rw [hr]; ring⟩
      choose f hfO hf using hterm
      refine ⟨∑ k : Fin n, f k, O.sum_mem (fun k _ => hfO k), ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => hf k)
    obtain ⟨r, hrO, hr⟩ := hsum_mem
    change (∑ k : Fin n, A.1 ⟨0, by omega⟩ k * A⁻¹.1 k ⟨0, by omega⟩) = 1 at hmul
    rw [hmul] at hr
    have hinv_eq : ϖ⁻¹ = r := by
      have := congrArg (fun x => ϖ⁻¹ * x) hr
      simpa [← mul_assoc, inv_mul_cancel₀ hϖ0] using this
    exact hϖinv (hinv_eq.symm ▸ hrO)
