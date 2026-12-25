import OMAStatements.S_mo_102995
import Mathlib

open OMA.S_mo_102995

theorem OMA.solution : type_of% @OMA.S_mo_102995.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _
    constructor
    · apply LinearMap.ext
      intro p
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, dOp, xOp,
        LinearMap.coe_mk, AddHom.coe_mk, Polynomial.derivative_mul, Polynomial.derivative_X,
        one_mul]
      ring
    · intro k p
      induction k with
      | zero => simp [dOp]
      | succ k ih =>
          cases k with
          | zero => simp [dOp, Polynomial.derivative_mul]
          | succ k =>
              have hsplit : Polynomial.X ^ (k + 1 + 1) * p =
                  Polynomial.X * (Polynomial.X ^ (k + 1) * p) := by ring
              have ih' : Polynomial.derivative (Polynomial.X ^ (k + 1) * p) =
                  Polynomial.X ^ (k + 1) * Polynomial.derivative p +
                  ((k + 1 : ℕ) : R) • (Polynomial.X ^ k * p) := by
                simp only [dOp, LinearMap.coe_mk, AddHom.coe_mk, Nat.add_sub_cancel] at ih
                exact sub_eq_iff_eq_add'.mp ih
              change Polynomial.derivative (Polynomial.X ^ (k + 1 + 1) * p) -
                Polynomial.X ^ (k + 1 + 1) * Polynomial.derivative p =
                ((k + 1 + 1 : ℕ) : R) • (Polynomial.X ^ (k + 1 + 1 - 1) * p)
              rw [hsplit, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, ih',
                mul_add, mul_smul_comm]
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
              have hpow : Polynomial.X * (Polynomial.X ^ k * p) = Polynomial.X ^ (k + 1) * p := by
                ring
              rw [hpow]
              ring
  · intro R _ M _ _ A B C
    noncomm_ring
  · intro n k hn
    unfold bernDim
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
    have hsub : 2 * n - 1 = m := by omega
    rw [hsub]
    have hsum : 2 * n + (k + 1) = (2 * n + k) + 1 := by omega
    rw [hsum, hm, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    omega
  · intro n₁ n₂ d₁ d₂ h1 h2
    omega
