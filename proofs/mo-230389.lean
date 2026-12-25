import OMAStatements.S_mo_230389
import Mathlib

namespace OMA.P_mo_230389

open OMA.S_mo_230389

lemma wpInner_re_self {n : ℕ} (w : Fin n → ℝ) (μ : Fin n → ℂ) :
    (wpInner w μ μ).re = ∑ i : Fin n, w i * ((μ i).re ^ 2 + (μ i).im ^ 2) := by
  unfold wpInner
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

lemma wpInner_pos {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {μ : Fin n → ℂ} (hμ : μ ≠ 0) :
    0 < (wpInner w μ μ).re := by
  rw [wpInner_re_self]
  have hex : ∃ i, μ i ≠ 0 := by
    by_contra hall; push_neg at hall; exact hμ (funext hall)
  rcases hex with ⟨i0, hi0⟩
  have hterm_pos : 0 < w i0 * ((μ i0).re ^ 2 + (μ i0).im ^ 2) := by
    refine mul_pos (hw i0) ?_
    have : (μ i0).re ≠ 0 ∨ (μ i0).im ≠ 0 := by
      by_contra h; push_neg at h; exact hi0 (Complex.ext h.1 h.2)
    rcases this with h | h <;> positivity
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := fun i => w i * ((μ i).re ^ 2 + (μ i).im ^ 2))
    (fun i _ => by have := hw i; positivity) (Finset.mem_univ i0))

lemma wpInner_conj_symm {n : ℕ} (w : Fin n → ℝ) (μ ν : Fin n → ℂ) :
    wpInner w ν μ = star (wpInner w μ ν) := by
  unfold wpInner
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

lemma wpOmega_I_smul {n : ℕ} (w : Fin n → ℝ) (μ ν : Fin n → ℂ) :
    wpOmega w μ (Complex.I • ν) = (wpInner w μ ν).re := by
  unfold wpOmega wpInner
  rw [Complex.im_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma wp_cauchy_schwarz {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (μ ν : Fin n → ℂ) :
    Complex.normSq (wpInner w μ ν) ≤ (wpInner w μ μ).re * (wpInner w ν ν).re := by
  by_cases hμ : μ = 0
  · subst hμ; simp [wpInner]
  · have hpos : 0 < (wpInner w μ μ).re := wpInner_pos hw hμ
    have hnonneg : ∀ t : ℝ, 0 ≤ (wpInner w (ν - ((wpInner w μ ν / ((wpInner w μ μ).re : ℂ)) * t) • μ)
        (ν - ((wpInner w μ ν / ((wpInner w μ μ).re : ℂ)) * t) • μ)).re := fun t => by
      rw [wpInner_re_self]
      exact Finset.sum_nonneg fun i _ => by have := hw i; positivity
    have h1 := hnonneg 1
    set c : ℂ := wpInner w μ ν / ((wpInner w μ μ).re : ℂ)
    have hexpand : wpInner w (ν - c • μ) (ν - c • μ) =
        wpInner w ν ν - c * wpInner w ν μ - star c * wpInner w μ ν + (star c * c) * wpInner w μ μ := by
      unfold wpInner
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul]
      ring
    have hcs_self : (wpInner w μ μ) = ((wpInner w μ μ).re : ℂ) := by
      apply Complex.ext
      · rfl
      · unfold wpInner; rw [Complex.im_sum, Complex.ofReal_im]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
    have hmul : (wpInner w μ μ).re * (wpInner w (ν - c • μ) (ν - c • μ)).re =
        (wpInner w μ μ).re * (wpInner w ν ν).re - Complex.normSq (wpInner w μ ν) := by
      rw [hexpand, wpInner_conj_symm w μ ν, hcs_self]
      simp only [c, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.normSq_apply]
      field_simp [ne_of_gt hpos]
      ring
    have : 0 ≤ (wpInner w μ μ).re * (wpInner w (ν - c • μ) (ν - c • μ)).re := by
      exact mul_nonneg (le_of_lt hpos) (by simpa [mul_one] using h1)
    linarith

end OMA.P_mo_230389

open OMA.P_mo_230389 OMA.S_mo_230389 in
theorem OMA.solution : type_of% @OMA.S_mo_230389.main := by
  intro n m w μ ν T β d hw
  refine ⟨⟨wpInner_conj_symm w μ ν,
    wpInner_pos hw,
    wp_cauchy_schwarz hw μ ν,
    by unfold wpOmega; rw [wpInner_conj_symm w μ ν, Complex.star_def, Complex.conj_im],
    wpOmega_I_smul w μ ν,
    fun hμ => by rw [wpOmega_I_smul]; exact wpInner_pos hw hμ,
    fun hT x hx => by
      rw [wpOmega_I_smul]
      exact wpInner_pos hw fun h0 => hx (hT (by rw [h0, map_zero]))⟩, ?_, by omega⟩
  intro hβ
  have hne : 2 * β ≠ 0 := by linarith
  have hgt : (-1 : ℝ) < 2 * β - 1 := by linarith
  rw [integral_rpow (Or.inl hgt)]
  simp only [Real.one_rpow, show 2 * β - 1 + 1 = 2 * β by ring,
    Real.zero_rpow hne, sub_zero]
