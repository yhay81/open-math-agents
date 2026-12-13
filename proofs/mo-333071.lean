import OMAStatements.S_mo_333071
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_333071

private lemma diracEig_eq_zero_iff (α β : ℝ) (m n : ℤ) :
    diracEig α β m n = 0 ↔ (m : ℝ) + α = 0 ∧ (n : ℝ) + β = 0 := by
  unfold diracEig
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · norm_num
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Complex.I_ne_zero
  rw [mul_eq_zero, or_iff_right hpi]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    exact ⟨hre, him⟩
  · rintro ⟨hm, hn⟩
    apply Complex.ext <;> simp [hm, hn]

private lemma int_add_half_ne_zero (k : ℤ) : (k : ℝ) + 1 / 2 ≠ 0 := by
  intro h
  have h2 : (2 * k + 1 : ℤ) = 0 := by
    have hr : ((2 * k + 1 : ℤ) : ℝ) = 0 := by
      push_cast
      linarith
    exact_mod_cast hr
  omega

theorem OMA.solution : type_of% @OMA.S_mo_333071.main := by
  intro α β hα hβ
  constructor
  · constructor
    · rintro ⟨m, n, h⟩
      rw [diracEig_eq_zero_iff] at h
      rcases hα with rfl | rfl
      · rcases hβ with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact absurd h.2 (int_add_half_ne_zero n)
      · exact absurd h.1 (int_add_half_ne_zero m)
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, 0, (diracEig_eq_zero_iff 0 0 0 0).mpr ⟨by simp, by simp⟩⟩
  · intro m n
    rw [diracEig_eq_zero_iff]
    simp
