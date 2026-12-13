import OMAStatements.S_mo_137291
import Mathlib.LinearAlgebra.Matrix.Kronecker

open OMA.S_mo_137291
open scoped Kronecker

private lemma kTheoryProd_one {R : Type} [CommRing R] {m k : ℕ}
    (P : Matrix (Fin m) (Fin m) R) :
    kTheoryProd P (1 : Matrix (Fin k) (Fin k) R) = 1 := by
  unfold kTheoryProd
  rw [← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]

private lemma kTheoryProd_mul {R : Type} [CommRing R] {m k : ℕ}
    (P : Matrix (Fin m) (Fin m) R) (L₁ L₂ : Matrix (Fin k) (Fin k) R) (hP : P * P = P) :
    kTheoryProd P L₁ * kTheoryProd P L₂ = kTheoryProd P (L₁ * L₂) := by
  unfold kTheoryProd
  have h1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have h3 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, h1, sub_zero]
  rw [add_mul, mul_add, mul_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [hP, h1, h2, h3, mul_one, Matrix.zero_kronecker, add_zero, zero_add]

theorem OMA.solution : type_of% @OMA.S_mo_137291.main := by
  intro R _ m k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P L₁ L₂ hP
    exact ⟨kTheoryProd_one P, kTheoryProd_mul P L₁ L₂ hP⟩
  · intro P L L_inv hP h1 h2
    refine ⟨?_, ?_⟩
    · rw [kTheoryProd_mul P L L_inv hP, h1, kTheoryProd_one]
    · rw [kTheoryProd_mul P L_inv L hP, h2, kTheoryProd_one]
  · intro P₁ P₂ L hP1 hP2 h12 h21
    constructor
    · unfold kTheoryProd
      rw [Matrix.zero_kronecker, zero_add, sub_zero, Matrix.one_kronecker_one]
    · unfold kTheoryProd
      have ha : P₁ * (1 - P₂) = P₁ := by rw [mul_sub, mul_one, h12, sub_zero]
      have hb : (1 - P₁) * P₂ = P₂ := by rw [sub_mul, one_mul, h12, sub_zero]
      have hc : (1 - P₁) * (1 - P₂) = 1 - (P₁ + P₂) := by
        rw [sub_mul, one_mul, ha, sub_sub, add_comm]
      rw [add_mul, mul_add, mul_add,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        h12, ha, hb, hc, mul_one, mul_one, one_mul, Matrix.zero_kronecker, zero_add,
        ← add_assoc, ← Matrix.add_kronecker]
  · intro P U U_inv L V V_inv hU hV
    unfold kTheoryProd
    have hsub : 1 - U * P * U_inv = U * (1 - P) * U_inv := by
      rw [mul_sub, sub_mul, mul_one, hU]
    have hV1 : V * (1 : Matrix (Fin k) (Fin k) R) * V_inv = 1 := by
      rw [mul_one, hV]
    rw [mul_add, add_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hsub, hV1]
