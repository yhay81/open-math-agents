import OMAStatements.S_mo_313094
import Mathlib.Data.Int.Basic

open OMA.S_mo_313094

private lemma chi_add_sigma (b₁ b₂pos b₂neg : ℕ) :
    eulerChar b₁ b₂pos b₂neg + signature b₂pos b₂neg = 2 * (1 - (b₁ : ℤ) + b₂pos) := by
  unfold eulerChar signature
  omega

private lemma ahs_formula (N : ℕ) (Q : ℤ) (b₁ b₂pos b₂neg : ℕ) :
    ahsVirtualDim N Q b₁ b₂pos b₂neg =
      4 * (N : ℤ) * Q - ((N : ℤ) ^ 2 - 1) * (1 - (b₁ : ℤ) + b₂pos) := by
  unfold ahsVirtualDim
  rw [chi_add_sigma]
  have hdiv : 2 * (1 - (b₁ : ℤ) + b₂pos) / 2 = 1 - (b₁ : ℤ) + b₂pos := by omega
  rw [hdiv]

theorem OMA.solution : type_of% @OMA.S_mo_313094.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b₁ b₂pos b₂neg
    refine ⟨chi_add_sigma b₁ b₂pos b₂neg, ?_⟩
    rw [chi_add_sigma]
    exact ⟨1 - (b₁ : ℤ) + b₂pos, rfl⟩
  · exact ahs_formula
  · intro N hN
    refine ⟨(N : ℤ) ^ 2 - 1, 4 * N - 1, ?_, ?_⟩
    · have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
      have hsq : (4 : ℤ) ≤ (N : ℤ) * (N : ℤ) := Int.mul_le_mul hN2 hN2 (by omega) (by omega)
      have hpow : (N : ℤ) ^ 2 = (N : ℤ) * (N : ℤ) := by
        rw [Int.pow_succ, Int.pow_one]
      omega
    · rw [ahs_formula]
      have h1 : (1 : ℤ) - ((0 : ℕ) : ℤ) + ((4 * N - 1 : ℕ) : ℤ) = 4 * (N : ℤ) := by omega
      rw [h1]
      have hmul : 4 * (N : ℤ) * ((N : ℤ) ^ 2 - 1) = ((N : ℤ) ^ 2 - 1) * (4 * (N : ℤ)) :=
        Int.mul_comm _ _
      omega
  · intro N Q b₁ b₂pos b₂neg
    rw [ahs_formula]
    omega
  · intro N Q M hN
    have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    have hsq : (4 : ℤ) ≤ (N : ℤ) * (N : ℤ) := Int.mul_le_mul hN2 hN2 (by omega) (by omega)
    have hpow : (N : ℤ) ^ 2 = (N : ℤ) * (N : ℤ) := by
      rw [Int.pow_succ, Int.pow_one]
    have hpos : (1 : ℤ) ≤ (N : ℤ) ^ 2 - 1 := by omega
    let target : ℤ := 4 * (N : ℤ) * Q - M
    refine ⟨Int.toNat (max target 0), ?_⟩
    rw [ahs_formula]
    have hcast : ((Int.toNat (max target 0) : ℕ) : ℤ) = max target 0 := by omega
    have hge : target ≤ max target 0 := by omega
    have hcoeff : ((N : ℤ) ^ 2 - 1) * (1 + max target 0) ≥ 1 * (1 + max target 0) := by
      have hnn : 0 ≤ 1 + max target 0 := by omega
      exact Int.mul_le_mul_of_nonneg_right hpos hnn
    have h1 : (1 : ℤ) - ((0 : ℕ) : ℤ) + ((Int.toNat (max target 0) : ℕ) : ℤ) = 1 + max target 0 := by
      omega
    rw [h1]
    omega
