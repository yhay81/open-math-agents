import OMAStatements.S_mo_240336
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
Disproof of `OMA.S_mo_240336.main` (MathOverflow 240336).
Credit: @yhay81
-/

private lemma center_is_scalar (Z : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hZ : Z ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)) :
    ∃ c : ℂ, c ≠ 0 ∧ Z.val = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let E12 : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  let E21 : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have h12 : E12.val * Z.val = Z.val * E12.val := by
    simpa using congrArg Units.val (hZ.comm E12).symm
  have h21 : E21.val * Z.val = Z.val * E21.val := by
    simpa using congrArg Units.val (hZ.comm E21).symm
  have hc0 : Z.val 1 0 = 0 := by
    have h00 := congrFun (congrFun h12 0) 0
    simp [E12, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact h00
  have had : Z.val 1 1 = Z.val 0 0 := by
    have h01 := congrFun (congrFun h12 0) 1
    simp [E12, Matrix.mul_apply, Fin.sum_univ_two] at h01
    linear_combination h01
  have hb0 : Z.val 0 1 = 0 := by
    have h00 := congrFun (congrFun h21 0) 0
    simp [E21, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact h00
  have hsc : Z.val = Z.val 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc0, had, hb0]
  have hne : Z.val 0 0 ≠ 0 := by
    intro h0
    have hdet : Z.val.det = 0 := by
      rw [hsc, h0, zero_smul, Matrix.det_zero]
    have hunit : IsUnit Z.val.det := (Matrix.isUnit_iff_isUnit_det Z.val).mp ⟨Z, rfl⟩
    exact hunit.ne_zero hdet
  exact ⟨Z.val 0 0, hne, hsc⟩

private lemma cayley_hamilton_2x2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring

private lemma trace_sq_2x2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (M ^ 2).trace = M.trace ^ 2 - 2 * M.det := by
  simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240336.main) := by
  rintro ⟨φ, hinj⟩
  let x : Equiv.Perm (Fin 5) :=
    ⟨fun i => ![1, 2, 3, 4, 0] i, fun i => ![4, 0, 1, 2, 3] i,
      by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
  let y : Equiv.Perm (Fin 5) :=
    ⟨fun i => ![0, 2, 4, 1, 3] i, fun i => ![0, 3, 1, 4, 2] i,
      by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
  have hx5 : x ^ 5 = 1 := by
    ext i; fin_cases i <;> rfl
  have hx_ne : x ≠ 1 := by
    intro h
    have h0 : x 0 = (1 : Equiv.Perm (Fin 5)) 0 := congrArg (fun σ => σ 0) h
    exact absurd h0 (by decide)
  have hconj : y * x * y⁻¹ = x ^ 2 := by
    ext i; fin_cases i <;> rfl
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (φ x)
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (φ y)
  have hA_not_scalar : ∀ c : ℂ, A.val ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro c hc
    have hA_cent : A ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
      rw [Subgroup.mem_center_iff]
      intro g
      apply Units.ext
      simp [hc]
    have hφx1 : φ x = 1 := by
      rw [← hA]
      exact (QuotientGroup.eq_one_iff A).mpr hA_cent
    exact hx_ne (hinj (hφx1.trans (map_one φ).symm))
  have hA5_cent : A ^ 5 ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hA, ← map_pow, hx5, map_one]
  obtain ⟨c, hc_ne, hA5⟩ := center_is_scalar (A ^ 5) hA5_cent
  have hA5' : A.val ^ 5 = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa using hA5
  have hBAB_cent : (B * A * B⁻¹) * (A ^ 2)⁻¹ ∈
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
    rw [← QuotientGroup.eq_one_iff]
    simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, hA, hB,
      ← map_inv, ← map_mul, ← map_pow, hconj]
  obtain ⟨lam, hlam_ne, hZ⟩ := center_is_scalar _ hBAB_cent
  have hBAB : B.val * A.val * B⁻¹.val = lam • (A.val ^ 2) := by
    have h1 : B.val * A.val * B⁻¹.val * (A⁻¹.val ^ 2) = lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simpa [mul_assoc] using hZ
    have hAinvA : A⁻¹.val * A.val = 1 := by
      have : (A⁻¹ * A : Matrix.GeneralLinearGroup (Fin 2) ℂ).val = 1 := by simp
      simpa using this
    calc B.val * A.val * B⁻¹.val
        = (B.val * A.val * B⁻¹.val * (A⁻¹.val ^ 2)) * (A.val ^ 2) := by
          simp only [sq, mul_assoc]
          rw [← mul_assoc A⁻¹.val A.val, hAinvA, one_mul, hAinvA, mul_one]
      _ = (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (A.val ^ 2) := by rw [h1]
      _ = lam • (A.val ^ 2) := by simp
  set M := A.val
  set s := M.trace
  set d := M.det
  have hd_ne : d ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp ⟨A, rfl⟩).ne_zero
  have hBB : B.val * B⁻¹.val = 1 := by
    have : (B * B⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ).val = 1 := by simp
    exact this
  have hBinvB : B⁻¹.val * B.val = 1 := by
    have : (B⁻¹ * B : Matrix.GeneralLinearGroup (Fin 2) ℂ).val = 1 := by simp
    exact this
  have htr : s = lam * (s ^ 2 - 2 * d) := by
    have h1 := congrArg Matrix.trace hBAB
    rw [Matrix.trace_mul_cycle, hBinvB, one_mul, Matrix.trace_smul, smul_eq_mul, trace_sq_2x2] at h1
    exact h1
  have hdet : d = lam ^ 2 * d ^ 2 := by
    have h1 := congrArg Matrix.det hBAB
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm B.val.det, mul_assoc, ← Matrix.det_mul, hBB,
      Matrix.det_one, mul_one, Matrix.det_smul, Fintype.card_fin, Matrix.det_pow] at h1
    exact h1
  have hlam2d : lam ^ 2 * d = 1 := by
    apply mul_right_cancel₀ hd_ne
    linear_combination -hdet
  have hquad : (s ^ 2 - d) * (s ^ 2 - 4 * d) = 0 := by
    have hsq : s ^ 2 = lam ^ 2 * (s ^ 2 - 2 * d) ^ 2 := by
      linear_combination (s + lam * (s ^ 2 - 2 * d)) * htr
    have hmul : d * s ^ 2 = (s ^ 2 - 2 * d) ^ 2 := by
      linear_combination d * hsq + (s ^ 2 - 2 * d) ^ 2 * hlam2d
    linear_combination -hmul
  rcases mul_eq_zero.mp hquad with h1 | h4
  · have hs2 : s ^ 2 = d := sub_eq_zero.mp h1
    have hM2 : M ^ 2 = s • M - s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hs2]; exact cayley_hamilton_2x2 M
    have hM3 : M ^ 3 = (-s ^ 3) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc M ^ 3 = M * M ^ 2 := by rw [pow_succ']
        _ = M * (s • M - s ^ 2 • 1) := by rw [hM2]
        _ = s • M ^ 2 - s ^ 2 • M := by simp [mul_sub, sq]
        _ = s • (s • M - s ^ 2 • 1) - s ^ 2 • M := by rw [hM2]
        _ = (-s ^ 3) • 1 := by
          ext i j; simp [smul_sub, smul_smul]; ring
    have hM6 : M ^ 6 = (s ^ 6) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc M ^ 6 = M ^ 3 * M ^ 3 := by rw [← pow_add]
        _ = ((-s ^ 3) • 1) * ((-s ^ 3) • 1) := by rw [hM3]
        _ = (s ^ 6) • 1 := by ext i j; simp; ring
    have hM6' : M ^ 6 = c • M := by
      calc M ^ 6 = M ^ 5 * M := by rw [pow_succ]
        _ = (c • 1) * M := by rw [hA5']
        _ = c • M := by simp
    have hMc : M = (s ^ 6 / c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hce : c • M = (s ^ 6) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := hM6'.symm.trans hM6
      have hinv := congrArg (fun X => c⁻¹ • X) hce
      simp only [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hinv
      rw [hinv, div_eq_inv_mul]
    exact hA_not_scalar (s ^ 6 / c) hMc
  · have hs2 : s ^ 2 = 4 * d := sub_eq_zero.mp h4
    have hs_ne : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_pow two_ne_zero] at hs2
      exact hd_ne (by linear_combination -hs2 / 4)
    let t : ℂ := s / 2
    let N : Matrix (Fin 2) (Fin 2) ℂ := M - t • 1
    have hN2 : N ^ 2 = 0 := by
      have hch := cayley_hamilton_2x2 M
      have ht2 : t ^ 2 = d := by
        dsimp [t]
        linear_combination hs2 / 4
      calc N ^ 2 = (M - t • 1) * (M - t • 1) := sq N
        _ = M ^ 2 - (2 * t) • M + (t ^ 2) • 1 := by
          ext i j; simp [sub_mul, mul_sub, sq]; ring
        _ = (s • M - d • 1) - s • M + d • 1 := by
          rw [hch, ht2, show 2 * t = s by dsimp [t]; ring]
        _ = 0 := by ext i j; simp
    have hMtN : M = t • 1 + N := by
      dsimp [N]; abel
    have hM_pow : ∀ k : ℕ, M ^ k = (t ^ k) • 1 + ((k : ℂ) * t ^ (k - 1)) • N := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, hMtN]
        have hNmul : N * N = 0 := by simpa [sq] using hN2
        have hcalc : ((t ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              ((k : ℂ) * t ^ (k - 1)) • N) * (t • 1 + N) =
            (t ^ (k + 1)) • 1 + (((k + 1 : ℕ) : ℂ) * t ^ k) • N := by
          cases k with
          | zero =>
            simp [add_mul, mul_add, pow_succ]
          | succ m =>
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
              hNmul, smul_zero, add_zero, smul_smul]
            ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.add_sub_cancel,
              Nat.cast_add, Nat.cast_one]
            ring
        exact hcalc
    have hM5 := hM_pow 5
    rw [hA5'] at hM5
    have h5t4 : (5 : ℂ) * t ^ 4 ≠ 0 := by
      apply mul_ne_zero (by norm_num)
      apply pow_ne_zero 4
      dsimp [t]
      exact div_ne_zero hs_ne (by norm_num)
    have hNsc : N = ((c - t ^ 5) / ((5 : ℂ) * t ^ 4)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h1 : ((5 : ℂ) * t ^ 4) • N = (c - t ^ 5) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        have hij := congrFun (congrFun hM5 i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat] at hij
        simp only [Matrix.smul_apply, smul_eq_mul]
        linear_combination -hij
      have h2 := congrArg (fun X => ((5 : ℂ) * t ^ 4)⁻¹ • X) h1
      simp only [smul_smul, inv_mul_cancel₀ h5t4, one_smul] at h2
      rw [h2, div_eq_inv_mul]
    have hMsc : M = (t + (c - t ^ 5) / ((5 : ℂ) * t ^ 4)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hMtN, hNsc, add_smul]
    exact hA_not_scalar _ hMsc
