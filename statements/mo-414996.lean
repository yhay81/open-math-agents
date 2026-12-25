import Mathlib

/-!
# Schwartz-Space Fourier Transform: Automorphism and Order-`4` Symmetry

Source: https://mathoverflow.net/questions/414996 (question body noting that
the Fourier transform is an automorphism of the Schwartz class and asking about
symmetries of `L`-functions in Booker's distributional framework).

For the Schwartz space `SchwartzMap ℝ ℂ` and the Fourier transform
`FourierTransform.fourier`:
1. `𝓕 (𝓕 f) x = f (-x)` for all `f : SchwartzMap ℝ ℂ` and `x : ℝ`.
2. `𝓕 (𝓕 (𝓕 (𝓕 f))) = f` (the Fourier transform has order dividing `4` on
   `SchwartzMap ℝ ℂ`!).
3. `FourierTransform.fourier` is bijective on `SchwartzMap ℝ ℂ` (induced by
   `FourierTransform.fourierCLE`).

What is not formalized: Booker's distributional characterization of automorphic
`L`-functions or infinitely many odd-order zeros of `GL(3)` `L`-functions.

Credit: @yhay81
-/

namespace OMA.S_mo_414996

theorem main : (∀ (f : SchwartzMap ℝ ℂ) (x : ℝ), FourierTransform.fourier (FourierTransform.fourier f) x = f (-x)) ∧ (∀ f : SchwartzMap ℝ ℂ, FourierTransform.fourier (FourierTransform.fourier (FourierTransform.fourier (FourierTransform.fourier f))) = f) ∧ Function.Bijective (FourierTransform.fourier : SchwartzMap ℝ ℂ → SchwartzMap ℝ ℂ) := by sorry

end OMA.S_mo_414996
