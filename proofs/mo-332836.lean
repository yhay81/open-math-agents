import OMAStatements.S_mo_332836
import Mathlib

namespace OMA.P_mo_332836

open OMA.S_mo_332836

lemma hermPair_conj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.conjTranspose = M)
    (u v : Fin n → ℂ) : star (hermPair M u v) = hermPair M v u := by
  unfold hermPair
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hjk : star (M j k) = M k j := by
    have := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ => N k j) hM
    simpa [Matrix.conjTranspose_apply] using this
  rw [hjk, star_star]; ring

lemma hermPair_smul_I_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    hermPair M (Complex.I • u) v = -Complex.I * hermPair M u v := by
  unfold hermPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I]; ring

lemma hermPair_smul_I_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    hermPair M u (Complex.I • v) = Complex.I * hermPair M u v := by
  unfold hermPair
  rw [Matrix.mulVec_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.smul_apply, smul_eq_mul]; ring

end OMA.P_mo_332836

open OMA.P_mo_332836 OMA.S_mo_332836 in
theorem OMA.solution : type_of% @OMA.S_mo_332836.main := by
  intro n m M M₁ M₂ u v c₁ c₂ f w₁ w₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hH, hpos⟩
    have hconj := hermPair_conj M hH u v
    have hsym : kahlerG M u v = kahlerG M v u := by
      unfold kahlerG
      have := congrArg Complex.re hconj
      simpa [Complex.star_def, Complex.conj_re] using this
    have hskew : kahlerW M u v = -kahlerW M v u := by
      unfold kahlerW
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hJI : hermPair M (Complex.I • u) (Complex.I • v) = hermPair M u v := by
      rw [hermPair_smul_I_left, hermPair_smul_I_right, ← mul_assoc]
      have : -Complex.I * Complex.I = 1 := by simp [Complex.I_mul_I]
      rw [this, one_mul]
    have hcompat : kahlerW M u (Complex.I • v) = kahlerG M u v := by
      unfold kahlerW kahlerG
      rw [hermPair_smul_I_right]
      simp [Complex.mul_im]
    refine ⟨hsym, hskew, by unfold kahlerG; rw [hJI], by unfold kahlerW; rw [hJI], hcompat, ?_⟩
    intro hu
    have hwc : kahlerW M u (Complex.I • u) = kahlerG M u u := by
      unfold kahlerW kahlerG; rw [hermPair_smul_I_right]; simp [Complex.mul_im]
    rw [hwc]; exact hpos u hu
  · rintro ⟨hH1, hp1⟩ ⟨hH2, hp2⟩ hc1 hc2
    constructor
    · simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH1, hH2,
        Complex.star_def, Complex.conj_ofReal]
    · intro x hx
      have hlin : hermPair ((c₁ : ℂ) • M₁ + (c₂ : ℂ) • M₂) x x =
          (c₁ : ℂ) * hermPair M₁ x x + (c₂ : ℂ) * hermPair M₂ x x := by
        unfold hermPair
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
      have hre : kahlerG ((c₁ : ℂ) • M₁ + (c₂ : ℂ) • M₂) x x =
          c₁ * kahlerG M₁ x x + c₂ * kahlerG M₂ x x := by
        unfold kahlerG; rw [hlin]; simp [Complex.mul_re]
      rw [hre]
      have := mul_pos hc1 (hp1 x hx)
      have := mul_pos hc2 (hp2 x hx)
      linarith
  · rintro ⟨hH, hpos⟩ hinj
    refine ⟨?_, ?_, ?_⟩
    · unfold kahlerW
      have := congrArg Complex.im (hermPair_conj M hH (f w₁) (f w₂))
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    · unfold kahlerW
      rw [map_smul, map_smul, hermPair_smul_I_left, hermPair_smul_I_right, ← mul_assoc]
      have : -Complex.I * Complex.I = 1 := by simp [Complex.I_mul_I]
      rw [this, one_mul]
    · intro hw
      have hfw : f w₁ ≠ 0 := fun h0 => hw (hinj (by rw [h0, map_zero]))
      rw [map_smul]
      unfold kahlerW
      rw [hermPair_smul_I_right]
      have : (Complex.I * hermPair M (f w₁) (f w₁)).im = kahlerG M (f w₁) (f w₁) := by
        unfold kahlerG; simp [Complex.mul_im]
      rw [this]; exact hpos (f w₁) hfw
  · constructor
    · exact Matrix.conjTranspose_one
    · intro x hx
      unfold kahlerG hermPair
      simp only [Matrix.one_mulVec, Complex.re_sum]
      have hnn : ∀ j : Fin n, 0 ≤ (star (x j) * x j).re := fun j => by
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
        nlinarith [mul_self_nonneg (x j).re, mul_self_nonneg (x j).im]
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, x j₀ ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      have hpos : 0 < (star (x j₀) * x j₀).re := by
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
        have : (x j₀).re ≠ 0 ∨ (x j₀).im ≠ 0 := by
          by_contra h; push Not at h
          exact hj₀ (Complex.ext h.1 h.2)
        rcases this with hr | hi
        · nlinarith [mul_self_pos.mpr hr, mul_self_nonneg (x j₀).im]
        · nlinarith [mul_self_nonneg (x j₀).re, mul_self_pos.mpr hi]
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j₀))
  · unfold kahlerW hermPair
    simp only [Matrix.one_mulVec, Complex.im_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : u j * star (v j) = star (star (u j) * v j) := by rw [star_mul', star_star]
    rw [star_star, this, Complex.star_def, Complex.conj_im]
