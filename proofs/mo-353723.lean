import OMAStatements.S_mo_353723
import Mathlib

namespace OMA.P_mo_353723

open OMA.S_mo_353723

end OMA.P_mo_353723

open OMA.P_mo_353723 OMA.S_mo_353723 in
theorem OMA.solution : type_of% @OMA.S_mo_353723.main := by
  intro n x i p₁ p₂ p₃ p₄ t lam Ric
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hs
    unfold spherePoly at hs
    by_contra h
    push_neg at h
    have hx0 : ∀ j : Fin (n + 1), x j = 0 := fun j => by linarith [h j]
    simp [hx0] at hs
  · have hfn : (fun s : ℝ => spherePoly (Function.update x i (x i + s))) =
        (fun s : ℝ => (x i + s) ^ 2 + ((∑ j ∈ Finset.univ.erase i, x j ^ 2) - 1)) := by
      ext s
      unfold spherePoly
      have := Finset.add_sum_erase Finset.univ (fun j : Fin (n + 1) => (Function.update x i (x i + s) j) ^ 2) (Finset.mem_univ i)
      rw [← this, Function.update_self]
      have hrest : ∑ j ∈ Finset.univ.erase i, (Function.update x i (x i + s) j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, x j ^ 2 :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest]; ring
    rw [hfn]
    have h1 : HasDerivAt (fun s : ℝ => x i + s) 1 0 := (hasDerivAt_id 0).const_add (x i)
    have h2 := (h1.pow 2).add_const ((∑ j ∈ Finset.univ.erase i, x j ^ 2) - 1)
    exact h2.congr_deriv (by norm_num)
  · intro h1 h2 a b ha1 ha2 hb1 hb2
    constructor
    · by_contra ha
      have hp1 : p₁ = 0 := (mul_eq_zero.mp (by linarith : a * p₁ = 0)).resolve_left ha
      have hp2 : p₂ = 0 := (mul_eq_zero.mp (by linarith : a * p₂ = 0)).resolve_left ha
      rw [hp1, hp2] at h1; norm_num at h1
    · by_contra hb
      have hp3 : p₃ = 0 := (mul_eq_zero.mp (by linarith : b * p₃ = 0)).resolve_left hb
      have hp4 : p₄ = 0 := (mul_eq_zero.mp (by linarith : b * p₄ = 0)).resolve_left hb
      rw [hp3, hp4] at h2; norm_num at h2
  · have hd : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    constructor
    · field_simp [hd]; ring
    · intro h
      have := (div_eq_iff hd).mp h
      linarith
  · intro hn hE
    have htr : Ric.trace = (n : ℝ) * lam := by
      rw [hE, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
    refine ⟨htr, ?_⟩
    unfold tracelessRic
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [htr, hE, mul_div_cancel_left₀ _ hn0, sub_self]
  · intro _
    unfold tracelessRic
    exact sub_eq_zero
  · intro hn hE
    have htr : Ric.trace = (n : ℝ) * lam := by
      rw [hE, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    constructor
    · intro h0; rw [h0, Matrix.trace_zero]
    · intro ht0
      have hlam0 : lam = 0 := (mul_eq_zero.mp (htr.symm.trans ht0)).resolve_left hn0
      rw [hE, hlam0, zero_smul]
  · unfold einsteinTensor
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  · intro hn
    have htrG : (einsteinTensor Ric).trace = (1 - (n : ℝ) / 2) * Ric.trace := by
      unfold einsteinTensor
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      ring
    constructor
    · intro hG
      have h0 : (1 - (n : ℝ) / 2) * Ric.trace = 0 := by rw [← htrG, hG, Matrix.trace_zero]
      have hne : (1 - (n : ℝ) / 2) ≠ 0 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have ht0 : Ric.trace = 0 := (mul_eq_zero.mp h0).resolve_left hne
      unfold einsteinTensor at hG
      rw [ht0, zero_div, zero_smul, sub_zero] at hG
      exact hG
    · intro hR
      unfold einsteinTensor
      rw [hR, Matrix.trace_zero, zero_div, zero_smul, sub_zero]
