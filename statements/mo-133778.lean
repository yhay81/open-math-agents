import Mathlib

/-!
# Punctured Riemann Surface Euler Characteristics and CY3 Hodge Diamonds

Source: https://mathoverflow.net/q/133778 (question body).

The question asks whether every Calabi-Yau threefold with `h^{2,1} = 1` has
complex moduli space of the form `ℙ¹ \ {p_1, ..., p_k}` rather than, for
example, a punctured elliptic curve `E \ {p_1, ..., p_k}`.

We formalize the exact topological invariants distinguishing punctured curves
of genus `g` and the Hodge-diamond Euler characteristic of Calabi-Yau
threefolds with `h^{2,1} = 1`:
1. Euler characteristic of a `k`-punctured genus-`g` compact Riemann surface:
   `punctChi g k = 2 - 2 * g - k`, and for `k ≥ 1`, its first Betti number
   (rank of free fundamental group) is `punctB1 g k = 2 * g + k - 1`, obeying
   `punctChi g k = 1 - punctB1 g k`.
2. Comparing `ℙ¹ \ {k₀ pts}` (`g = 0`) and a punctured elliptic curve
   `E \ {k₁ pts}` (`g = 1`): for equal puncture count `k`,
   `punctChi 0 k = punctChi 1 k + 2` (never homeomorphic for equal `k`!);
   their Euler characteristics and `b₁` coincide iff `k₀ = k₁ + 2` (for
   instance `ℙ¹ \ {3 pts}` and `E \ {1 pt}` both have `χ = -1` and `b₁ = 2`,
   while having distinct puncture counts `3 ≠ 1`).
3. Hyperbolicity threshold: `punctChi g k < 0 ↔ 2 * g + k ≥ 3` (matching
   `ℙ¹ \ {≥ 3 pts}` and `E \ {≥ 1 pt}`).
4. Calabi-Yau threefold topological Euler characteristic (with `h^{1,0} = h^{2,0} = 0`,
   `h^{0,0} = h^{3,0} = 1`): `cy3Chi h11 h21 = 2 * (h11 - h21)`. For `h^{2,1} = 1`,
   `cy3Chi h11 1 = 2 * (h11 - 1)` is always even and `≥ -2` (for `h11 ≥ 0`),
   and mirror symmetry `(h11, h21) ↦ (h21, h11)` negates `χ` (`-200` for the
   quintic threefold and `+200` for its mirror with `h^{2,1} = 1`).

Not stated: complex structure moduli spaces of Calabi-Yau threefolds,
Griffiths transversality, Picard-Fuchs equations, and whether a punctured
elliptic curve occurs for some `h^{2,1} = 1` CY3.

Credit: @yhay81
-/

namespace OMA.S_mo_133778

/-- Euler characteristic `2 - 2g - k` of a `k`-punctured genus-`g` surface. -/
def punctChi (g k : ℤ) : ℤ :=
  2 - 2 * g - k

/-- First Betti number `2g + k - 1` of a `k`-punctured genus-`g` surface (`k ≥ 1`). -/
def punctB1 (g k : ℤ) : ℤ :=
  2 * g + k - 1

/-- Euler characteristic `2(h^{1,1} - h^{2,1})` of a Calabi-Yau threefold. -/
def cy3Chi (h11 h21 : ℤ) : ℤ :=
  2 * (h11 - h21)

theorem main : (∀ g k : ℤ, punctChi g k = 1 - punctB1 g k) ∧ (∀ k : ℤ, punctChi 0 k = punctChi 1 k + 2 ∧ punctChi 0 k ≠ punctChi 1 k) ∧ (∀ k₀ k₁ : ℤ, (punctChi 0 k₀ = punctChi 1 k₁ ↔ k₀ = k₁ + 2) ∧ (punctB1 0 k₀ = punctB1 1 k₁ ↔ k₀ = k₁ + 2)) ∧ (punctChi 0 3 = -1 ∧ punctChi 1 1 = -1 ∧ punctB1 0 3 = 2 ∧ punctB1 1 1 = 2) ∧ (∀ g k : ℤ, punctChi g k < 0 ↔ 3 ≤ 2 * g + k) ∧ (∀ h11 h21 : ℤ, cy3Chi h21 h11 = -cy3Chi h11 h21 ∧ (2 : ℤ) ∣ cy3Chi h11 h21 ∧ (0 ≤ h11 → -2 ≤ cy3Chi h11 1) ∧ cy3Chi 1 101 = -200 ∧ cy3Chi 101 1 = 200) := by sorry

end OMA.S_mo_133778
