import OMAStatements.S_mo_384365
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.NumberTheory.Real.Irrational

theorem OMA.solution : type_of% @OMA.S_mo_384365.main := by
  have hirr : ∀ (a b : ℤ), (a : ℝ) * Real.sqrt 2 = (b : ℝ) → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha
      simp only [Int.cast_zero, zero_mul] at hab
      exact ⟨rfl, Int.cast_eq_zero.mp hab.symm⟩
    · exfalso
      have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
      have hsq : Real.sqrt 2 = ((b : ℚ) / (a : ℚ) : ℚ) := by
        push_cast
        exact (eq_div_iff haR).mpr (by linarith)
      exact irrational_sqrt_two ⟨(b : ℚ) / (a : ℚ), hsq.symm⟩
  have h1_mem1 : (1 : ℂ) ∈ OMA.S_mo_384365.Λ₁ := ⟨1, 0, by simp⟩
  have hi_mem1 : Complex.I ∈ OMA.S_mo_384365.Λ₁ := ⟨0, 1, by simp⟩
  have h0_mem1 : (0 : ℂ) ∈ OMA.S_mo_384365.Λ₁ := ⟨0, 0, by simp⟩
  have h1_mem2 : (1 : ℂ) ∈ OMA.S_mo_384365.Λ₂ := ⟨1, 0, by simp⟩
  have h0_mem2 : (0 : ℂ) ∈ OMA.S_mo_384365.Λ₂ := ⟨0, 0, by simp⟩
  have hsqi_mem2 : ((Real.sqrt 2 : ℂ) * Complex.I) ∈ OMA.S_mo_384365.Λ₂ := ⟨0, 1, by simp⟩
  have hnonisog : ∀ α : ℂ, (∀ z ∈ OMA.S_mo_384365.Λ₁, α * z ∈ OMA.S_mo_384365.Λ₂) → α = 0 := by
    intro α hα
    rcases hα 1 h1_mem1 with ⟨a, b, hab⟩
    rcases hα Complex.I hi_mem1 with ⟨c, d, hcd⟩
    rw [mul_one] at hab
    have hre := congrArg Complex.re hcd
    have him := congrArg Complex.im hcd
    rw [hab] at hre him
    simp only [add_mul, mul_assoc, Complex.add_re, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one] at hre him
    have hb0 : b = 0 := (hirr b (-c) (by push_cast; linarith)).1
    have hd0 : d = 0 := (hirr d a (by linarith)).1
    have ha0 : a = 0 := (hirr d a (by linarith)).2
    rw [hab, ha0, hb0]
    simp
  have hdiag : ∀ H ∈ OMA.S_mo_384365.NS, H 0 1 = 0 ∧ H 1 0 = 0 := by
    intro H hH
    constructor
    · -- H 0 1 = 0
      rcases hH 1 0 h1_mem1 h0_mem1 0 1 h0_mem2 h1_mem2 with ⟨m₁, hm₁⟩
      rcases hH Complex.I 0 hi_mem1 h0_mem1 0 1 h0_mem2 h1_mem2 with ⟨m₂, hm₂⟩
      rcases hH 1 0 h1_mem1 h0_mem1 0 ((Real.sqrt 2 : ℂ) * Complex.I) h0_mem2 hsqi_mem2 with ⟨m₃, hm₃⟩
      rcases hH Complex.I 0 hi_mem1 h0_mem1 0 ((Real.sqrt 2 : ℂ) * Complex.I) h0_mem2 hsqi_mem2 with ⟨m₄, hm₄⟩
      simp only [map_zero, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_zero, zero_mul, add_zero, zero_add, mul_one,
        Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im,
        mul_neg, sub_zero, neg_zero] at hm₁ hm₂ hm₃ hm₄
      rw [hm₂] at hm₃
      rw [hm₁] at hm₄
      have hre0 : (H 0 1).re = 0 := by
        have h := hirr m₂ (-m₃) (by push_cast; linarith)
        rw [hm₂, h.1, Int.cast_zero]
      have him0 : (H 0 1).im = 0 := by
        have h := hirr m₁ m₄ (by linarith)
        rw [hm₁, h.1, Int.cast_zero]
      exact Complex.ext hre0 him0
    · -- H 1 0 = 0
      rcases hH 0 1 h0_mem1 h1_mem1 1 0 h1_mem2 h0_mem2 with ⟨m₁, hm₁⟩
      rcases hH 0 Complex.I h0_mem1 hi_mem1 1 0 h1_mem2 h0_mem2 with ⟨m₂, hm₂⟩
      rcases hH 0 1 h0_mem1 h1_mem1 ((Real.sqrt 2 : ℂ) * Complex.I) 0 hsqi_mem2 h0_mem2 with ⟨m₃, hm₃⟩
      rcases hH 0 Complex.I h0_mem1 hi_mem1 ((Real.sqrt 2 : ℂ) * Complex.I) 0 hsqi_mem2 h0_mem2 with ⟨m₄, hm₄⟩
      simp only [map_zero, map_one, Complex.conj_I,
        mul_zero, zero_mul, add_zero, zero_add, mul_one,
        Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im,
        mul_neg, sub_zero, neg_zero] at hm₁ hm₂ hm₃ hm₄
      have hre_eq : (H 1 0).re = -(m₂ : ℝ) := by linarith
      rw [hre_eq] at hm₃
      rw [hm₁] at hm₄
      have hre0 : (H 1 0).re = 0 := by
        have h := hirr m₂ (-m₃) (by push_cast; linarith)
        rw [hre_eq, h.1, Int.cast_zero, neg_zero]
      have him0 : (H 1 0).im = 0 := by
        have h := hirr m₁ m₄ (by linarith)
        rw [hm₁, h.1, Int.cast_zero]
      exact Complex.ext hre0 him0
  refine ⟨hnonisog, hdiag, ?_⟩
  intro hmem
  let ev01 : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M 0 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : Submodule.span ℂ OMA.S_mo_384365.NS ≤ LinearMap.ker ev01 := by
    rw [Submodule.span_le]
    intro H hH
    exact (hdiag H hH).1
  have hzero : ev01 OMA.S_mo_384365.dz1_wedge_dz2bar = 0 := hle hmem
  change (if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then (1 : ℂ) else 0) = 0 at hzero
  simp at hzero
