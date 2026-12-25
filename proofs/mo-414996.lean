import OMAStatements.S_mo_414996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_414996.main := by
  have hsq : ∀ (f : SchwartzMap ℝ ℂ) (x : ℝ),
      FourierTransform.fourier (FourierTransform.fourier f) x = f (-x) := by
    intro f x
    have hinv : FourierTransform.fourierInv (FourierTransform.fourier f) (-x) = f (-x) := by
      rw [FourierTransform.fourierInv_fourier_eq]
    rw [SchwartzMap.fourierInv_apply_eq] at hinv
    have heq : (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ))
        (FourierTransform.fourier (FourierTransform.fourier f))) (-x) =
        FourierTransform.fourier (FourierTransform.fourier f) x := by
      change FourierTransform.fourier (FourierTransform.fourier f) (-(-x)) = _
      rw [neg_neg]
    exact heq.symm.trans hinv
  refine ⟨hsq, ?_, ?_⟩
  · intro f
    ext x
    rw [hsq (FourierTransform.fourier (FourierTransform.fourier f)) x, hsq f (-x), neg_neg]
  · exact (FourierTransform.fourierCLE (R := ℂ) (E := SchwartzMap ℝ ℂ)).bijective
