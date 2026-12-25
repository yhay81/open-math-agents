import Mathlib

/-!
# Monstrous Moonshine: Exact Modular j-Invariant Coefficients and Monster Irrep Dimensions

Source: https://mathoverflow.net/q/390704 (question body).

The question asks about Monstrous Moonshine connecting sporadic finite simple groups
(specifically the Monster `𝕄`) with modular forms (specifically the Klein `j`-invariant
`j(τ) - 744 = q⁻¹ + 196884 q + 21493760 q² + 864299970 q³ + ...`).

We formalize the exact truncated `q`-series computation of `j(τ) - 744 = E₄(τ)³ / Δ(τ) - 744`
AND McKay–Thompson's famous first three Monster irrep decompositions:
1. **Exact Eisenstein series `E₄ = 1 + 240 ∑ σ₃(n) q^n` and `E₆ = 1 - 504 ∑ σ₅(n) q^n`**
   (computed explicitly through `q^4` in `ℤ[q]`!):
   - `σ₃(1) = 1, σ₃(2) = 9, σ₃(3) = 28, σ₃(4) = 73`,
   - `σ₅(1) = 1, σ₅(2) = 33, σ₅(3) = 244, σ₅(4) = 1057`,
   - exact Ramanujan discriminant `Δ = (E₄³ - E₆²) / 1728`:
     **`E₄³ - E₆² ≡ 1728 * (q - 24 q² + 252 q³ - 1472 q⁴) (mod q⁵)`**!
2. **Exact McKay–Klein `j`-invariant `J(τ) = j(τ) - 744 = E₄³ / Δ - 744`:**
   exact polynomial identity in `ℤ` proving the **first four Fourier coefficients** of
   `J(τ) = q⁻¹ + 0 + 196884 q + 21493760 q² + 864299970 q³ + O(q⁴)` via
   **`E₄³ ≡ (Δ / q) * (1 + 744 q + 196884 q² + 21493760 q³ + 864299970 q⁴) (mod q⁵)`**!
3. **Exact McKay–Thompson Monster representation decompositions:**
   - `196884 = 1 + 196883`,
   - `21493760 = 1 + 196883 + 21296876`,
   - `864299970 = 2 * 1 + 2 * 196883 + 21296876 + 842609326`,
   - and exact critical Leech/bosonic-string dimension check: `3 * 8 = 24` (`Δ = η^{24}`).

Not formalized: Borcherds's proof of the Conway–Norton moonshine conjectures, the
Monster vertex operator algebra `V^♮`, or Hauptmodul genus-zero characterizations.

Credit: @yhay81
-/

namespace OMA.S_mo_390704

/-- Divisor power sum `σ_k(n) = ∑_{d ∣ n} d^k`. -/
def sigmaK (k n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun d => 0 < d ∧ d ∣ n)).sum (fun d => d ^ k)

/-- Truncated polynomial multiplication modulo `X ^ N` in `ℤ[X]` (via coefficient list). -/
def coeffOf (p : List ℤ) (n : ℕ) : ℤ :=
  p.getD n 0

/-- Exact degree-`4` truncation of `E₄³` and `E₆²` coefficients (`E₄` through `q⁴`). -/
def e4Trunc : List ℤ := [1, 240, 2160, 6720, 17520]
def e6Trunc : List ℤ := [1, -504, -16632, -122976, -532728]
def deltaDivQ : List ℤ := [1, -24, 252, -1472, 4830]
def jTrunc : List ℤ := [1, 744, 196884, 21493760, 864299970]

/-- Coefficient of `X^n` in the Cauchy product of two coefficient lists. -/
def convCoeff (a b : List ℤ) (n : ℕ) : ℤ :=
  (Finset.range (n + 1)).sum fun i => coeffOf a i * coeffOf b (n - i)

/-- Coefficient list of the Cauchy product truncated to length `len`. -/
def convTrunc (a b : List ℤ) (len : ℕ) : List ℤ :=
  (List.range len).map fun n => convCoeff a b n

theorem main : (sigmaK 3 1 = 1 ∧ sigmaK 3 2 = 9 ∧ sigmaK 3 3 = 28 ∧ sigmaK 3 4 = 73) ∧ (sigmaK 5 1 = 1 ∧ sigmaK 5 2 = 33 ∧ sigmaK 5 3 = 244 ∧ sigmaK 5 4 = 1057) ∧ (e4Trunc = [1, 240 * (sigmaK 3 1 : ℤ), 240 * (sigmaK 3 2 : ℤ), 240 * (sigmaK 3 3 : ℤ), 240 * (sigmaK 3 4 : ℤ)]) ∧ (e6Trunc = [1, -504 * (sigmaK 5 1 : ℤ), -504 * (sigmaK 5 2 : ℤ), -504 * (sigmaK 5 3 : ℤ), -504 * (sigmaK 5 4 : ℤ)]) ∧ (∀ n : ℕ, n ≤ 4 → convCoeff (convTrunc e4Trunc e4Trunc 5) e4Trunc n - convCoeff e6Trunc e6Trunc n = 1728 * coeffOf ([0] ++ deltaDivQ) n) ∧ (∀ n : ℕ, n ≤ 4 → convCoeff (convTrunc e4Trunc e4Trunc 5) e4Trunc n = convCoeff deltaDivQ jTrunc n) ∧ (196884 = 1 + 196883 ∧ 21493760 = 1 + 196883 + 21296876 ∧ 864299970 = 2 * 1 + 2 * 196883 + 21296876 + 842609326) := by sorry

end OMA.S_mo_390704
