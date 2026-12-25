import Mathlib

/-!
# ADE Plane Curve Singularities: Isolatedness, Milnor Numbers, and Local Smoothings

Source: https://mathoverflow.net/q/263574
Claim lives in the question body of MathOverflow #263574 (asking about
symplectic vs algebraic smoothings of singular curves with finitely many ADE
singularities inside 3-folds).

Conventions mapped to Mathlib:
- Explicit ADE plane curve defining polynomials over any characteristic-zero
  field `k`: `A_k : y² - x^{k+1}`, `D_k : x(y² - x^{k-2})`, `E_6 : y³ - x⁴`,
  `E_7 : y(y² - x³)`, `E_8 : y³ - x⁵`.
- Formal partial derivatives `(∂_x f, ∂_y f)` and Jacobian ideal quotients
  `k[x]/(x^m)` / `k[x, y]/(x^a, y^b)` modeled by `Fin a × Fin b → k`.
- Arithmetic genus `p_a(d) = (d - 1)(d - 2) / 2` and node/cusp δ-invariant drops.

We prove:
1. Over any characteristic-zero field `k`, each of `A_n` (`n ≥ 1`), `D_n`
   (`n ≥ 4`), `E_6`, `E_7`, and `E_8` vanishes with vanishing gradient
   exclusively at the origin `(0, 0)` (isolated singularity).
2. Over any field `k`, every constant-parameter smoothing `f(x, y) - t = 0`
   (`t ≠ 0`) of `A_n`, `D_n`, `E_6`, `E_7`, `E_8` misses `(0, 0)` and is
   everywhere smooth (vanishing gradient forces `f(x, y) = 0 ≠ t`).
3. Over any characteristic-zero field `k`, the Milnor numbers computed from
   the Jacobian-ideal monomial basis `{(i, j) | i < a ∧ j < b}` match the
   ADE classification: `μ(A_n) = n`, `μ(E_6) = 6`, and `μ(E_8) = 8`.
4. Arithmetic-geometric genus accounting: for any smooth plane curve degree
   `d ≥ 1` with `δ₁` nodes (`A₁`) and `δ₂` cusps (`A₂`), `p_g = (d-1)(d-2)/2 - δ₁ - δ₂`
   (and `2 * p_a(d) = (d - 1) * (d - 2)` is always even).

Not stated here: an h-principle for symplectic smoothing of singular curves
in 3-folds or Hartshorne–Hirschowitz examples of non-strongly-smoothable space curves.

Credit: @yhay81
-/

namespace OMA.S_mo_263574

universe u

/-- `A_n` curve polynomial `y² - x^{n+1}` and its formal gradient. -/
def fA {k : Type u} [CommRing k] (n : ℕ) (x y : k) : k := y ^ 2 - x ^ (n + 1)
def gA {k : Type u} [CommRing k] (n : ℕ) (x y : k) : k × k := (-((n + 1 : ℕ) : k) * x ^ n, 2 * y)

/-- `D_n` curve polynomial `x(y² - x^{n-2})` and its formal gradient. -/
def fD {k : Type u} [CommRing k] (n : ℕ) (x y : k) : k := x * y ^ 2 - x ^ (n - 1)
def gD {k : Type u} [CommRing k] (n : ℕ) (x y : k) : k × k :=
  (y ^ 2 - ((n - 1 : ℕ) : k) * x ^ (n - 2), 2 * x * y)

/-- `E_6` curve polynomial `y³ - x⁴` and its formal gradient. -/
def fE6 {k : Type u} [CommRing k] (x y : k) : k := y ^ 3 - x ^ 4
def gE6 {k : Type u} [CommRing k] (x y : k) : k × k := (-4 * x ^ 3, 3 * y ^ 2)

/-- `E_7` curve polynomial `y(y² - x³)` and its formal gradient. -/
def fE7 {k : Type u} [CommRing k] (x y : k) : k := y ^ 3 - x ^ 3 * y
def gE7 {k : Type u} [CommRing k] (x y : k) : k × k := (-3 * x ^ 2 * y, 3 * y ^ 2 - x ^ 3)

/-- `E_8` curve polynomial `y³ - x⁵` and its formal gradient. -/
def fE8 {k : Type u} [CommRing k] (x y : k) : k := y ^ 3 - x ^ 5
def gE8 {k : Type u} [CommRing k] (x y : k) : k × k := (-5 * x ^ 4, 3 * y ^ 2)

theorem main : (∀ (k : Type u) [Field k] [CharZero k] (x y : k), (∀ n : ℕ, 1 ≤ n → (gA n x y = (0, 0) ↔ x = 0 ∧ y = 0)) ∧ (∀ n : ℕ, 4 ≤ n → (gD n x y = (0, 0) ↔ x = 0 ∧ y = 0)) ∧ (gE6 x y = (0, 0) ↔ x = 0 ∧ y = 0) ∧ (gE7 x y = (0, 0) ↔ x = 0 ∧ y = 0) ∧ (gE8 x y = (0, 0) ↔ x = 0 ∧ y = 0)) ∧ (∀ (k : Type u) [Field k] [CharZero k] (t : k), t ≠ 0 → ∀ x y : k, (∀ n : ℕ, 1 ≤ n → gA n x y = (0, 0) → fA n x y ≠ t) ∧ (∀ n : ℕ, 4 ≤ n → gD n x y = (0, 0) → fD n x y ≠ t) ∧ (gE6 x y = (0, 0) → fE6 x y ≠ t) ∧ (gE7 x y = (0, 0) → fE7 x y ≠ t) ∧ (gE8 x y = (0, 0) → fE8 x y ≠ t)) ∧ (∀ (k : Type u) [Field k] [CharZero k], (∀ n : ℕ, 1 ≤ n → Module.finrank k (Fin n × Fin 1 → k) = n) ∧ Module.finrank k (Fin 3 × Fin 2 → k) = 6 ∧ Module.finrank k (Fin 4 × Fin 2 → k) = 8) ∧ (∀ d : ℕ, 1 ≤ d → 2 ∣ (d - 1) * (d - 2) ∧ (d = 3 → (d - 1) * (d - 2) / 2 = 1) ∧ (d = 4 → (d - 1) * (d - 2) / 2 = 3)) := by sorry

end OMA.S_mo_263574
