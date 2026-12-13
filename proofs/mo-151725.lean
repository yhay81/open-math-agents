import OMAStatements.S_mo_151725
import Mathlib

open OMA.S_mo_151725 MeasureTheory

private lemma part1 {n : ℕ} (a : E n → E n → ℂ) (x y : E n) :
    kernel a x y = F2 a x (y - x) := by
  unfold kernel F2
  congr 1
  ext ξ
  have h : inner ℝ (x - y) ξ = -inner ℝ ξ (y - x) := by
    rw [real_inner_comm, ← neg_sub, inner_neg_right]
  rw [h]
  push_cast
  ring_nf

private lemma F2_eq {n : ℕ} (a : E n → E n → ℂ) (x : E n) :
    F2 a x = FourierTransform.fourier (a x) := by
  funext z
  rw [Real.fourier_eq']
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_151725.main := by
  intro n a hc hi hF
  refine ⟨part1 a, fun x ξ => ?_⟩
  have key := (hi x).fourierInv_fourier_eq (by rw [← F2_eq]; exact hF x) (hc x).continuousAt
    (v := ξ)
  rw [← key, Real.fourierInv_eq', ← F2_eq]
  congr 1
  ext z
  rw [part1, add_sub_cancel_left, smul_eq_mul, mul_comm]
