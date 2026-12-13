import OMAStatements.S_mo_304404

open MeasureTheory Set

namespace OMA_Helpers

open OMA.S_mo_304404

lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := by
  have h := integral_exp_neg_mul_rpow (p := (1 : ℝ)) (b := a) zero_lt_one ha
  simp only [Real.rpow_one, div_one, Real.rpow_neg_one, Real.Gamma_add_one one_ne_zero,
    Real.Gamma_one, mul_one] at h
  exact h

end OMA_Helpers

open OMA_Helpers OMA.S_mo_304404 in
theorem OMA.solution : type_of% @OMA.S_mo_304404.main := by
  intro lam α hα h0 hpos
  refine ⟨?_, ?_, ?_⟩
  · intro hinj
    let e0 : ℕ → ℝ := fun k => if k = 0 then 1 else 0
    have heq : spectralFracLap lam α e0 = spectralFracLap lam α 0 := by
      funext k
      cases k with
      | zero =>
        simp only [spectralFracLap, h0, Real.zero_rpow (by linarith : α / 2 ≠ 0), zero_mul]
      | succ k =>
        simp [spectralFracLap, e0]
    have h10 : e0 0 = (0 : ℕ → ℝ) 0 := congrFun (hinj heq) 0
    simp [e0] at h10
  · intro c hc0
    constructor
    · funext k
      cases k with
      | zero =>
        simp [spectralFracLap, spectralGreen, hc0]
      | succ k =>
        have hlk : 0 < lam (k + 1) := hpos (k + 1) (Nat.succ_pos k)
        simp only [spectralFracLap, spectralGreen, Nat.succ_ne_zero, ↓reduceIte]
        rw [← mul_assoc, ← Real.rpow_add hlk, add_neg_cancel, Real.rpow_zero, one_mul]
    · funext k
      cases k with
      | zero =>
        simp [spectralGreen, hc0]
      | succ k =>
        have hlk : 0 < lam (k + 1) := hpos (k + 1) (Nat.succ_pos k)
        simp only [spectralFracLap, spectralGreen, Nat.succ_ne_zero, ↓reduceIte]
        rw [← mul_assoc, ← Real.rpow_add hlk, neg_add_cancel, Real.rpow_zero, one_mul]
  · intro k hk
    have hlk : 0 < lam k := hpos k hk
    have ha : 0 < (lam k) ^ (α / 2) := Real.rpow_pos_of_pos hlk (α / 2)
    rw [integral_exp_neg_mul_Ioi ha, Real.rpow_neg hlk.le]
