import OMAStatements.S_mo_107984
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

theorem OMA.solution : type_of% @OMA.S_mo_107984.main := by
  have hSU2 : ∀ (g : Matrix (Fin 2) (Fin 2) ℂ),
      g.conjTranspose * g = 1 → g.det = 1 →
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ g.mulVec v = v) → g = 1 := by
    intro g hunit hdet ⟨v, hv_ne, hv_fix⟩
    have hadj : g.conjTranspose = g.adjugate := by
      calc g.conjTranspose
          = g.conjTranspose * 1 := (Matrix.mul_one _).symm
        _ = g.conjTranspose * (g * g.adjugate) := by rw [Matrix.mul_adjugate, hdet, one_smul]
        _ = (g.conjTranspose * g) * g.adjugate := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * g.adjugate := by rw [hunit]
        _ = g.adjugate := Matrix.one_mul _
    have h00 : star (g 0 0) = g 1 1 := by
      have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hadj
      simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using h
    have h01 : star (g 1 0) = -g 0 1 := by
      have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hadj
      simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using h
    have hg11 : g 1 1 = star (g 0 0) := h00.symm
    have hg01 : g 0 1 = -star (g 1 0) := by
      rw [← neg_neg (g 0 1), ← h01]
    have hdet' : g 0 0 * star (g 0 0) + g 1 0 * star (g 1 0) = 1 := by
      rw [Matrix.det_fin_two, hg11, hg01] at hdet
      linear_combination hdet
    have hnorm : (g 0 0).re ^ 2 + (g 0 0).im ^ 2 + (g 1 0).re ^ 2 + (g 1 0).im ^ 2 = 1 := by
      have hre := congr_arg Complex.re hdet'
      simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.one_re] at hre
      linarith
    have hrow0 : (g 0 0 - 1) * v 0 + g 0 1 * v 1 = 0 := by
      have h := congr_fun hv_fix 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      linear_combination h
    have hrow1 : g 1 0 * v 0 + (g 1 1 - 1) * v 1 = 0 := by
      have h := congr_fun hv_fix 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      linear_combination h
    have hdet1 : (g 0 0 - 1) * (g 1 1 - 1) - g 0 1 * g 1 0 = 0 := by
      have hv0 : ((g 0 0 - 1) * (g 1 1 - 1) - g 0 1 * g 1 0) * v 0 = 0 := by
        linear_combination (g 1 1 - 1) * hrow0 - g 0 1 * hrow1
      have hv1 : ((g 0 0 - 1) * (g 1 1 - 1) - g 0 1 * g 1 0) * v 1 = 0 := by
        linear_combination -g 1 0 * hrow0 + (g 0 0 - 1) * hrow1
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := by
          intro h1
          apply hv_ne
          ext i
          fin_cases i <;> simp [h0, h1]
        exact (mul_eq_zero.mp hv1).resolve_right h1
      · exact (mul_eq_zero.mp hv0).resolve_right h0
    have hre_a : (g 0 0).re = 1 := by
      rw [hg11, hg01] at hdet1
      have hre := congr_arg Complex.re hdet1
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
        Complex.zero_re] at hre
      nlinarith
    have ha_im : (g 0 0).im = 0 := by nlinarith
    have hc_re : (g 1 0).re = 0 := by nlinarith
    have hc_im : (g 1 0).im = 0 := by nlinarith
    have ha : g 0 0 = 1 := Complex.ext hre_a ha_im
    have hc : g 1 0 = 0 := Complex.ext hc_re hc_im
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hc, hg11, hg01]
  refine ⟨hSU2, ?_, ?_⟩
  · intro H hH V
    by_cases htriv : ∀ g ∈ H, g = 1
    · right
      have htop : V = ⊤ := by
        ext v
        simp only [Submodule.mem_top, iff_true]
        intro g hg
        rw [htriv g hg, Matrix.one_mulVec]
      rw [htop, finrank_top, Module.finrank_fin_fun]
    · left
      push Not at htriv
      obtain ⟨g, hgH, hg_ne⟩ := htriv
      have hbot : V = ⊥ := by
        ext v
        simp only [Submodule.mem_bot]
        constructor
        · intro hv
          by_contra hv_ne
          exact hg_ne (hSU2 g (hH g hgH).1 (hH g hgH).2 ⟨v, hv_ne, hv g hgH⟩)
        · rintro rfl g' _
          exact Matrix.mulVec_zero g'
      rw [hbot, finrank_bot]
  · intro J
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
    · intro W
      have hspan : W = Submodule.span ℝ ({(![1, 0] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
        ext v
        rw [Submodule.mem_span_singleton]
        constructor
        · intro hv
          have hv1 : v 1 = 0 := by
            have h := congr_fun hv 1
            simp only [J, Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_zero] at h
            linarith
          refine ⟨v 0, ?_⟩
          ext i
          fin_cases i <;> simp [hv1]
        · rintro ⟨c, rfl⟩
          ext i
          fin_cases i <;> simp [J, Matrix.mulVec_diagonal]
      rw [hspan]
      apply finrank_span_singleton
      intro h
      have h0 := congr_fun h 0
      norm_num at h0
