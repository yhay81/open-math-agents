import Mathlib

/-!
# Divisor Line Bundle `𝒪(nD)` Transition Cocycles and Real Even-Power Positivity

Source: https://mathoverflow.net/questions/14755 (question body comparing
holomorphic and smooth real line bundles `𝒪(nD)` associated to a codimension-one
submanifold `D`).

1. Transition cocycle of `𝒪(nD)`: given local defining units `z : ι → X → Kˣ`
   (on a group `Kˣ` modeling nonvanishing functions on overlaps), define
   `φ n i j x := (z i x * (z j x)⁻¹) ^ n` for `n : ℤ`. Then for all `m n : ℤ`:
   - normalization: `φ n i i x = 1`,
   - inversion: `φ n j i x = (φ n i j x)⁻¹`,
   - cocycle: `φ n i j x * φ n j k x = φ n i k x`,
   - tensor additivity: `φ (m + n) i j x = φ m i j x * φ n i j x`
     (so `𝒪((m + n)D) ≅ 𝒪(mD) ⊗ 𝒪(nD)`!).
2. Real smooth analogue: for every `x : ℝˣ` and even `n : ℤ`, the real
   transition function `(x : ℝ) ^ n` is strictly positive (explaining why even
   `𝒪(nD)` have trivial real orientation class / transition into `ℝ_{>0}`!),
   while for odd `n : ℤ`, `(-1 : ℝ) ^ n = -1 < 0`.

What is not formalized: constructing smooth/holomorphic vector bundles from an
atlas or classifying real line bundles via `H¹(M, ℤ/2ℤ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_14755

theorem main : (∀ (ι X G : Type) [CommGroup G] (z : ι → X → G), let φ : ℤ → ι → ι → X → G := fun n i j x ↦ (z i x * (z j x)⁻¹) ^ n; (∀ n i x, φ n i i x = 1) ∧ (∀ n i j x, φ n j i x = (φ n i j x)⁻¹) ∧ (∀ n i j k x, φ n i j x * φ n j k x = φ n i k x) ∧ (∀ m n i j x, φ (m + n) i j x = φ m i j x * φ n i j x)) ∧ (∀ n : ℤ, (Even n → ∀ x : ℝˣ, 0 < (x : ℝ) ^ n) ∧ (Odd n → (-1 : ℝ) ^ n = -1)) := by sorry

end OMA.S_mo_14755
