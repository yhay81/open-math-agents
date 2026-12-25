import Mathlib

/-!
# Unitary Discrete-Series `(𝔰𝔩(2, ℝ), SO(2))`-Module `D_j` and Casimir Action (MO 508651)

Source: https://mathoverflow.net/q/508651
Claims live in Comment C[8]:
- Comment C[8] (André Henriques) describes the Hilbert-space norm on a simple `(𝔤, K)`-module
  for `G = SL(2, ℝ)`: declaring the 1-dimensional weight spaces `M(j + 2n)` orthogonal, when the
  quadratic Casimir acts by `j² - 2j`, the raising operator `M(j + 2n) → M(j + 2n + 2)` has norm
  `|(n + 1)(n + j)|^{1/2}`.

Conventions mapped to Mathlib:
- Fix a real parameter `j : ℝ` with `0 < j`, and let `V := ℕ →₀ ℝ` be the algebraic direct sum of
  1-dimensional weight spaces spanned by `Finsupp.single n 1` (weight `j + 2n`).
- Define the raising weight coefficient `raiseCoeff j n := Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + j))`.
- Define the `ℝ`-linear operators on `V`:
  - `hOp j (single n r) := single n ((j + 2 * n) * r)` (Cartan generator `H`).
  - `eOp j (single n r) := single (n + 1) (raiseCoeff j n * r)` (raising operator `E`).
  - `fOp j (single 0 _) := 0`, `fOp j (single (n + 1) r) := single n (-(raiseCoeff j n) * r)`
    (lowering operator `F`).
- Define the quadratic Casimir operator `casimirOp j := (hOp j).comp (hOp j) - 2 • hOp j + 4 • (eOp j).comp (fOp j)`.
- Define the orthogonal weight-space inner product `ip v w := v.sum (fun n r => r * w n)`.
- We prove:
  1. **Exact `𝔰𝔩(2, ℝ)` commutation relations**: `[H, E] = 2E`, `[H, F] = -2F`, and `[E, F] = H`.
  2. **Constant quadratic Casimir**: `casimirOp j = (j ^ 2 - 2 * j) • LinearMap.id` on all of `V`.
  3. **Exact raising-operator norm & lowest-weight property**: for every `n : ℕ`,
     `ip (eOp j (single n 1)) (eOp j (single n 1)) = ((n : ℝ) + 1) * ((n : ℝ) + j)` (so
     `Real.sqrt (ip (eOp j e_n) (eOp j e_n)) = raiseCoeff j n`), `eOp j (single n 1) ≠ 0`,
     `fOp j (single 0 1) = 0`, and `fOp j (single (n + 1) 1) ≠ 0`.
  4. **Exact skew-adjointness (unitarity)**: `∀ v w : V, ip (eOp j v) w = -ip v (fOp j w)` and
     `∀ v w : V, ip (hOp j v) w = ip v (hOp j w)` (plus orthogonality of distinct weight spaces
     `m ≠ n → ip (single m 1) (single n 1) = 0`).

What is not stated: bounded-operator globalization to a strongly continuous unitary
representation of `SL(2, ℝ)` on `ℓ²(ℕ)`, or existence of a symmetric monoidal category containing
both `(𝔤, K)`-modules and unitary representations.

Credit: @yhay81
-/

namespace OMA.S_mo_508651

/-- Raising operator norm coefficient `√((n + 1)(n + j))`. -/
noncomputable def raiseCoeff (j : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + j))

/-- Cartan generator `H` acting by weight `j + 2n` on basis vector `n`. -/
noncomputable def hOp (j : ℝ) : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  Finsupp.lsum ℝ (fun n : ℕ =>
    { toFun := fun r => Finsupp.single n ((j + 2 * (n : ℝ)) * r)
      map_add' := fun a b => by rw [mul_add, Finsupp.single_add]
      map_smul' := fun s a => by dsimp only [RingHom.id_apply]; rw [Finsupp.smul_single]; simp only [smul_eq_mul]; rw [mul_left_comm] })

/-- Raising operator `E` mapping basis vector `n` to `raiseCoeff j n • e_{n+1}`. -/
noncomputable def eOp (j : ℝ) : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  Finsupp.lsum ℝ (fun n : ℕ =>
    { toFun := fun r => Finsupp.single (n + 1) (raiseCoeff j n * r)
      map_add' := fun a b => by rw [mul_add, Finsupp.single_add]
      map_smul' := fun s a => by dsimp only [RingHom.id_apply]; rw [Finsupp.smul_single]; simp only [smul_eq_mul]; rw [mul_left_comm] })

/-- Lowering operator `F` killing `e_0` and mapping `e_{n+1}` to `-raiseCoeff j n • e_n`. -/
noncomputable def fOp (j : ℝ) : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  Finsupp.lsum ℝ (fun n : ℕ =>
    match n with
    | 0 => 0
    | m + 1 =>
      { toFun := fun r => Finsupp.single m (-(raiseCoeff j m) * r)
        map_add' := fun a b => by rw [mul_add, Finsupp.single_add]
        map_smul' := fun s a => by dsimp only [RingHom.id_apply]; rw [Finsupp.smul_single]; simp only [smul_eq_mul]; rw [mul_left_comm] })

/-- Quadratic Casimir operator `Ω = H² - 2H + 4EF` of `𝔰𝔩(2, ℝ)`. -/
noncomputable def casimirOp (j : ℝ) : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  (hOp j).comp (hOp j) - (2 : ℝ) • hOp j + (4 : ℝ) • (eOp j).comp (fOp j)

/-- Inner product on `ℕ →₀ ℝ` making the weight basis vectors pairwise orthogonal unit vectors. -/
noncomputable def ip (v w : ℕ →₀ ℝ) : ℝ :=
  v.sum (fun n r => r * w n)

/-- For every `j > 0`, `(hOp j, eOp j, fOp j)` is a unitary lowest-weight `𝔰𝔩(2, ℝ)`-module with
Casimir eigenvalue `j² - 2j`, raising norm `√((n+1)(n+j))`, `F = -E*`, and `H = H*`. -/
theorem main : ∀ (j : ℝ), 0 < j → ((hOp j).comp (eOp j) - (eOp j).comp (hOp j) = (2 : ℝ) • eOp j) ∧ ((hOp j).comp (fOp j) - (fOp j).comp (hOp j) = (-2 : ℝ) • fOp j) ∧ ((eOp j).comp (fOp j) - (fOp j).comp (eOp j) = hOp j) ∧ (casimirOp j = (j ^ 2 - 2 * j) • LinearMap.id) ∧ (∀ n : ℕ, ip (eOp j (Finsupp.single n 1)) (eOp j (Finsupp.single n 1)) = ((n : ℝ) + 1) * ((n : ℝ) + j) ∧ eOp j (Finsupp.single n 1) ≠ 0 ∧ fOp j (Finsupp.single (n + 1) 1) ≠ 0) ∧ fOp j (Finsupp.single 0 1) = 0 ∧ (∀ m n : ℕ, m ≠ n → ip (Finsupp.single m 1) (Finsupp.single n 1) = 0) ∧ (∀ v w : ℕ →₀ ℝ, ip (eOp j v) w = -ip v (fOp j w) ∧ ip (hOp j v) w = ip v (hOp j w)) := by sorry

end OMA.S_mo_508651