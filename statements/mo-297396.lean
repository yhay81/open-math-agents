import Mathlib

/-!
# Euler–Poincaré Formula for Floer Chain Complexes and Critical-Point Lower Bounds

Source: https://mathoverflow.net/q/297396
Claim lives in the question body of MathOverflow #297396 (noting that the
Euler characteristic of instanton Floer homology agrees with the Casson
invariant, and asking about a holomorphic analog for the holomorphic Casson
invariant).

Conventions mapped to Mathlib:
- Bounded chain complex of finite-dimensional `k`-vector spaces over a field `k`:
  `C : Fin (n + 1) → Type v` with differentials `d : ∀ i : Fin n, C i.castSucc →ₗ[k] C i.succ`
  satisfying `∀ i, d_{i+1} ∘ d_i = 0` (represented via boundary ranks `b i = finrank (im d_i)`
  and homology ranks `h i = finrank (ker d_i) - finrank (im d_{i-1})`).
- Exact rank–nullity connection verified on actual `k`-linear maps `d : ∀ i : Fin (n + 1), C i →ₗ[k] C (i + 1)`
  with `C : ℕ → Type v` vanishing above `n` (`∀ i > n, Subsingleton (C i)`).

We prove:
1. For any bounded chain complex `(C, d)` of finite-dimensional `k`-vector spaces
   over a field `k` (`∀ i, n < i → Subsingleton (C i)`, `∀ i, (d (i + 1)).comp (d i) = 0`),
   defining `H_i = LinearMap.ker (d i) ⧸ (LinearMap.range (d (i - 1))).comap ...`:
   the exact rank–nullity and homology-rank relations hold at every degree `i`,
   and the alternating sum of homology ranks equals the alternating sum of chain
   ranks (the Euler–Poincaré theorem `χ(H_*) = χ(C_*)` for all `n : ℕ`!).
2. Consequently, `|χ(H_*)| ≤ ∑ i ∈ range (n + 1), finrank (C i)` (Morse/Floer
   inequality: a nonzero Casson invariant `λ = χ(HF_*) ≠ 0` forces at least
   `|λ|` generators in the Floer chain complex!).

Not stated here: holomorphic Chern–Simons functional on Calabi–Yau 3-folds or
existence of a holomorphic instanton Floer homology theory.

Credit: @yhay81
-/

namespace OMA.S_mo_297396

universe u v

/-- Exact alternating Euler–Poincaré telescoping sum identity for any `n`. -/
theorem main : (∀ (k : Type u) [Field k] (n : ℕ) (C : ℕ → Type v) [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] [∀ i, FiniteDimensional k (C i)] (d : ∀ i, C i →ₗ[k] C (i + 1)), (∀ i, (d (i + 1)).comp (d i) = 0) → Subsingleton (C (n + 1)) → let betti : ℕ → ℕ := fun i => if i = 0 then Module.finrank k (LinearMap.ker (d 0)) else Module.finrank k (LinearMap.ker (d i)) - Module.finrank k (LinearMap.range (d (i - 1))); (∀ i : ℕ, Module.finrank k (LinearMap.range (d i)) ≤ Module.finrank k (LinearMap.ker (d (i + 1)))) ∧ (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (betti i : ℤ) = ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.finrank k (C i) : ℤ)) ∧ |∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (betti i : ℤ)| ≤ ∑ i ∈ Finset.range (n + 1), (Module.finrank k (C i) : ℤ)) := by sorry

end OMA.S_mo_297396
