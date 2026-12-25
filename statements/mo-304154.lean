import Mathlib

/-!
# Fargues–Fontaine Curve: Frobenius Quotient Radius Domain and Degree-0 Divisor Theory

Source: https://mathoverflow.net/q/304154 (question body and comments C1–C3).

The question asks about the moduli interpretation / universal property of the
Fargues–Fontaine curve `X_{E, F}` (whose closed points bijectively correspond to
Frobenius equivalence classes of characteristic-`0` untilts of `F`, i.e., points of the
adic punctured open unit disk `Y_F` modulo the Frobenius action `φ`).

We formalize the exact foundational algebra and radius-quotient geometry:
1. **Frobenius endomorphism in characteristic `p`:** for any prime `p` and commutative
   ring `F` of characteristic `p`:
   - `x ↦ x^p` preserves addition, multiplication, `0`, and `1` (`frobenius F p`),
   - over any field `F` of characteristic `p` (in particular an algebraically closed
     perfectoid field `F`), Frobenius is **injective**, and `F` is **perfect** when
     `frobenius F p` is bijective (every element has a unique `p`-th root!),
   - for any `n : ℕ`, `frobenius^[n] x = x^(p^n)`.
2. **Exact Frobenius quotient fundamental domain on the punctured unit disk `(0, 1)`:**
   for any `p : ℕ` with `2 ≤ p` and any base radius `α : ℝ` with `0 < α < 1`, the
   Frobenius action `r ↦ r^(p^n)` (`n : ℤ`) on radii `r ∈ (0, 1)` satisfies:
   - **strict orbit monotonicity:** `m < n → r^(p^n) < r^(p^m)` (since `0 < r < 1`!),
   - **exact unique fundamental-domain representative:** for **every** `r ∈ (0, 1)`, there
     exists a **unique** `n : ℤ` such that **`α^p < r^(p^n) ≤ α`** (identifying the radial
     parameter space `(0, 1) / φ^ℤ` of `X_F = Y_F / φ^ℤ` with the half-open annulus
     `(α^p, α]`!),
   - **fixed-point freeness:** for all `r ∈ (0, 1)` and `n : ℤ`, `r^(p^n) = r ↔ n = 0`!
3. **Degree homomorphism & `Pic⁰` kernel on divisors:** on any type `X` (e.g., closed
   points `|X_{E,F}|`), `deg (D : X →₀ ℤ) = D.sum (fun _ m => m)` is an `AddMonoidHom`,
   and its kernel `Div⁰(X)` is an `AddSubgroup` closed under `±` and `0` (matching the
   exact sequence `0 → Div⁰ → Div → ℤ → 0` used in the Fargues–Fontaine slope/bundle
   theory `μ(E) = deg(E) / rk(E)`!).

Not formalized: adic spaces, Witt vectors `W(𝒪_F)`, Fontaine's period rings `B_e, B_dR`,
or the classification of vector bundles on `X_{E, F}`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_304154

/-- Frobenius-shifted radius `r ↦ r^(p^n)` on `(0, 1)` for `n : ℤ`. -/
noncomputable def frobRad (p : ℕ) (n : ℤ) (r : ℝ) : ℝ :=
  r ^ ((p : ℝ) ^ n)

/-- Degree homomorphism `deg : (X →₀ ℤ) →+ ℤ` on divisors. -/
noncomputable def divDeg (X : Type u) : (X →₀ ℤ) →+ ℤ where
  toFun D := D.sum fun _ m => m
  map_zero' := by simp
  map_add' D₁ D₂ := by
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem main : ∀ (p : ℕ) (hp : 2 ≤ p) (hprime : Nat.Prime p) (F : Type u) [Field F] [CharP F p] [ExpChar F p] (x y : F) (k : ℕ) (α r : ℝ) (m n : ℤ) (X : Type u) (D₁ D₂ : X →₀ ℤ) (pt : X) (d : ℤ), (frobenius F p x = x ^ p ∧ (frobenius F p x = frobenius F p y → x = y) ∧ (frobenius F p)^[k] x = x ^ (p ^ k)) ∧ (0 < α → α < 1 → 0 < r → r < 1 → frobRad p 0 r = r ∧ frobRad p (m + n) r = frobRad p m (frobRad p n r) ∧ (m < n → frobRad p n r < frobRad p m r) ∧ (frobRad p n r = r ↔ n = 0) ∧ ∃! j : ℤ, α ^ p < frobRad p j r ∧ frobRad p j r ≤ α) ∧ (divDeg X (D₁ + D₂) = divDeg X D₁ + divDeg X D₂ ∧ divDeg X (Finsupp.single pt d) = d ∧ (divDeg X D₁ = 0 → divDeg X D₂ = 0 → divDeg X (D₁ - D₂) = 0)) := by sorry

end OMA.S_mo_304154
