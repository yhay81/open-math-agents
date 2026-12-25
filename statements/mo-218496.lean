import Mathlib

/-!
# Toric Degenerations, Divisor Vanishing Orders, Orbit Point Counts, and Unipotent Monodromy

Source: https://mathoverflow.net/q/218496 (question body).

The question considers a Nishinou–Siebert toric degeneration `f : X → 𝔸¹` from a toric
variety `X` to `𝔸¹`, its central fiber `Y = f⁻¹(0) = ⋃ D_i` (a normal-crossing union of
toric divisors), the dense torus inclusion `i : T → X`, and the nearby-cycle sheaf
`ψ_f R i_* ℂ_T`.

We formalize the exact combinatorial, arithmetic, and monodromy-logarithm foundations:
1. **Toric monomial map `f(x) = ∏_{i=1}^n x_i^{a_i}` on `Kⁿ` (for any field `K`):**
   - **central fiber stratification:** `f(x) = 0 ↔ ∃ i : Fin n, 1 ≤ a i ∧ x i = 0`,
   - **dense torus disjointness:** every point `x` of the dense torus `T = {x | ∀ i, x i ≠ 0}`
     satisfies `f(x) ≠ 0` (`T ⊆ X \ Y`),
   - **reduced normal-crossing criterion:** `f` vanishes to order `a i = ⟨m, v_i⟩` along the
     toric divisor `D_i = {x_i = 0}`, and `a i ∈ {0, 1}` gives the exact squarefree
     normal-crossing central fiber `∏_{i ∈ S} x_i = 0`!
2. **Exact point count over `𝔽_q` for `f(x) = x₁ ⋯ x_n` (inclusion–exclusion!):**
   - total affine space `|𝔽_q^n| = q^n`,
   - dense torus `|T(𝔽_q)| = (q - 1)^n`,
   - central fiber `|Y(𝔽_q)| = q^n - (q - 1)^n` (strictly equal to `∑_{k=1}^n (-1)^{k-1} C(n, k) q^{n-k}`!),
   - for `n ≥ 1`, `q = 1` (`𝔽₁` Euler characteristic!) gives `χ(T) = 0` and `χ(Y) = 1`!
3. **Maximal unipotent monodromy logarithm `N = J_r - I` on nearby cycles `ψ_f`:**
   for the `r`-component normal-crossing degeneration `x₁ ⋯ x_r = t`, define the
   superdiagonal nilpotent Jordan block `nilpJ r` (`(i, j) ↦ if i.val + 1 = j.val then 1 else 0`):
   - **exact power law:** `(nilpJ r)^k (i, j) = if i.val + k = j.val then 1 else 0` for ALL `k : ℕ`,
   - **exact maximal nilpotency index `r`:** `(nilpJ r) ^ r = 0` AND for `r ≥ 1`,
     `(nilpJ r) ^ (r - 1) ≠ 0`!
   (So `exp(N) = ∑_{k=0}^{r-1} N^k / k!` is the exact unipotent monodromy operator `T`
   acting on the nearby-cycle sheaf `ψ_f` of a normal-crossing degeneration of depth `r`!)

Not formalized: perverse sheaves, Deligne's nearby-cycle functor `ψ_f`, Fourier–Deligne
transform, or Nishinou–Siebert tropical degenerations.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_218496

/-- Toric monomial map `f(x) = ∏ x_i^{a_i}` on `Kⁿ`. -/
def toricMon {K : Type u} [CommRing K] {n : ℕ} (a : Fin n → ℕ) (x : Fin n → K) : K :=
  ∏ i : Fin n, x i ^ a i

/-- Superdiagonal nilpotent Jordan block `N` of size `r` (`N_{i, i+1} = 1`). -/
def nilpJ (r : ℕ) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

theorem main : ∀ (K : Type u) [Field K] (n r k : ℕ) (a : Fin n → ℕ) (x : Fin n → K) (q : ℤ), (toricMon a x = 0 ↔ ∃ i : Fin n, 1 ≤ a i ∧ x i = 0) ∧ ((∀ i : Fin n, x i ≠ 0) → toricMon a x ≠ 0) ∧ (∑ m ∈ (Finset.range (n + 1)).filter (1 ≤ ·), (-1 : ℤ) ^ (m - 1) * (Nat.choose n m : ℤ) * q ^ (n - m) = q ^ n - (q - 1) ^ n) ∧ (1 ≤ n → (1 - 1 : ℤ) ^ n = 0 ∧ (1 : ℤ) ^ n - (1 - 1 : ℤ) ^ n = 1) ∧ (∀ i j : Fin r, (nilpJ r ^ k) i j = if i.val + k = j.val then 1 else 0) ∧ (nilpJ r ^ r = 0) ∧ (1 ≤ r → nilpJ r ^ (r - 1) ≠ 0) := by sorry

end OMA.S_mo_218496
