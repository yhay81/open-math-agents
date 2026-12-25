import OMAStatements.S_mo_370962
import Mathlib

namespace OMA.P_mo_370962

open OMA.S_mo_370962

lemma opComm_DX_apply (p : Polynomial ℚ) :
    opComm derivD mulX p = p := by
  simp only [opComm, LinearMap.sub_apply, LinearMap.comp_apply, derivD, mulX,
    LinearMap.mulLeft_apply, Polynomial.derivative_mul, Polynomial.derivative_X,
    one_mul]
  ring

lemma mulX_pow_apply (k : ℕ) (p : Polynomial ℚ) :
    (mulX ^ k) p = Polynomial.X ^ k * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp only [mulX, LinearMap.mulLeft_apply, pow_succ', mul_assoc]

end OMA.P_mo_370962

open OMA.P_mo_370962 OMA.S_mo_370962 in
theorem OMA.solution : type_of% @OMA.S_mo_370962.main := by
  intro k ħ fx fy gx gy g h hx hy τ
  refine ⟨LinearMap.ext opComm_DX_apply, ?_, ?_, ⟨?_, ?_, ?_⟩, by ring, by ring, ?_⟩
  · refine LinearMap.ext fun p => ?_
    have := opComm_DX_apply p
    simp only [opComm, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul] at this ⊢
    rw [← smul_sub, this]
  · refine LinearMap.ext fun p => ?_
    simp only [opComm, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      mulX_pow_apply, derivD, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Polynomial.smul_eq_C_mul]
      ring
  · refine LinearMap.ext fun p => ?_
    have h4 : (4 : Polynomial ℚ) ≠ 0 := by
      have : (4 : Polynomial ℚ) = Polynomial.C (4 : ℚ) := (map_ofNat Polynomial.C 4).symm
      rw [this]; exact Polynomial.C_ne_zero.mpr (by norm_num)
    apply mul_left_cancel₀ h4
    have hc2 : Polynomial.C (2 : ℚ) = 2 := map_ofNat Polynomial.C 2
    simp only [opComm, slH, slE, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, mulX, derivD,
      LinearMap.mulLeft_apply, map_add, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, zero_mul, zero_add,
      one_mul, Polynomial.smul_eq_C_mul, hc2]
    ring
  · refine LinearMap.ext fun p => ?_
    have h4 : (4 : Polynomial ℚ) ≠ 0 := by
      have : (4 : Polynomial ℚ) = Polynomial.C (4 : ℚ) := (map_ofNat Polynomial.C 4).symm
      rw [this]; exact Polynomial.C_ne_zero.mpr (by norm_num)
    apply mul_left_cancel₀ h4
    have hc1 : Polynomial.C (-(1 / 2 : ℚ)) * 2 = -1 := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
    have hc2 : Polynomial.C (1 / 2 : ℚ) * 2 = 1 := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
    have hcm : Polynomial.C (-2 : ℚ) = -2 := by rw [map_neg, map_ofNat]
    simp only [opComm, slH, slF, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, mulX, derivD,
      LinearMap.mulLeft_apply, map_add, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, zero_mul, zero_add,
      one_mul, Polynomial.smul_eq_C_mul, hcm]
    have h1 : (4 : Polynomial ℚ) * (Polynomial.C (-(1 / 2 : ℚ)) * (Polynomial.X * p.derivative.derivative.derivative + 2 * p.derivative.derivative)) =
        -2 * (Polynomial.X * p.derivative.derivative.derivative + 2 * p.derivative.derivative) := by
      linear_combination (2 * (Polynomial.X * p.derivative.derivative.derivative + 2 * p.derivative.derivative)) * hc1
    have h2 : (4 : Polynomial ℚ) * (Polynomial.C (-(1 / 2 : ℚ)) * (Polynomial.C (1 / 2 : ℚ) * p.derivative.derivative)) =
        -p.derivative.derivative := by
      have hc : (4 : Polynomial ℚ) * (Polynomial.C (-(1 / 2 : ℚ)) * Polynomial.C (1 / 2 : ℚ)) = -1 := by
        rw [show (4 : Polynomial ℚ) = Polynomial.C 4 from (map_ofNat Polynomial.C 4).symm,
          ← map_mul, ← map_mul]; norm_num
      linear_combination p.derivative.derivative * hc
    have h3 : (4 : Polynomial ℚ) * (Polynomial.C (1 / 2 : ℚ) * (Polynomial.C (-(1 / 2 : ℚ)) * p.derivative.derivative)) =
        -p.derivative.derivative := by
      have hc : (4 : Polynomial ℚ) * (Polynomial.C (1 / 2 : ℚ) * Polynomial.C (-(1 / 2 : ℚ))) = -1 := by
        rw [show (4 : Polynomial ℚ) = Polynomial.C 4 from (map_ofNat Polynomial.C 4).symm,
          ← map_mul, ← map_mul]; norm_num
      linear_combination p.derivative.derivative * hc
    have h4eq : (4 : Polynomial ℚ) * (Polynomial.C (-(1 / 2 : ℚ)) * (Polynomial.X * p.derivative.derivative.derivative)) =
        -2 * (Polynomial.X * p.derivative.derivative.derivative) := by
      linear_combination (2 * (Polynomial.X * p.derivative.derivative.derivative)) * hc1
    linear_combination h1 + h2 - h3 - h4eq - 4 * p.derivative.derivative * hc1
  · refine LinearMap.ext fun p => ?_
    have h4 : (4 : Polynomial ℚ) ≠ 0 := by
      have : (4 : Polynomial ℚ) = Polynomial.C (4 : ℚ) := (map_ofNat Polynomial.C 4).symm
      rw [this]; exact Polynomial.C_ne_zero.mpr (by norm_num)
    apply mul_left_cancel₀ h4
    have hprod : (4 : Polynomial ℚ) * (Polynomial.C (1 / 2 : ℚ) * Polynomial.C (-(1 / 2 : ℚ))) = -1 := by
      rw [show (4 : Polynomial ℚ) = Polynomial.C 4 from (map_ofNat Polynomial.C 4).symm,
        ← map_mul, ← map_mul]; norm_num
    have hprod' : (4 : Polynomial ℚ) * (Polynomial.C (-(1 / 2 : ℚ)) * Polynomial.C (1 / 2 : ℚ)) = -1 := by
      rw [show (4 : Polynomial ℚ) = Polynomial.C 4 from (map_ofNat Polynomial.C 4).symm,
        ← map_mul, ← map_mul]; norm_num
    have hc2 : (4 : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ) = 2 := by
      rw [show (4 : Polynomial ℚ) = Polynomial.C 4 from (map_ofNat Polynomial.C 4).symm,
        ← map_mul, show (4 : ℚ) * (1 / 2) = 2 by norm_num, map_ofNat]
    simp only [opComm, slE, slF, slH, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, mulX, derivD,
      LinearMap.mulLeft_apply, map_add, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, zero_mul, zero_add,
      one_mul, Polynomial.smul_eq_C_mul]
    linear_combination (Polynomial.X * (Polynomial.X * p.derivative.derivative)) * hprod - (Polynomial.X * (Polynomial.X * p.derivative.derivative) + 4 * Polynomial.X * p.derivative + 2 * p) * hprod' - p * hc2
  · intro htr
    have h1 : derivD.comp mulX - mulX.comp derivD = LinearMap.id := LinearMap.ext opComm_DX_apply
    rw [← h1, map_sub, htr derivD mulX, sub_self]
