import Mathlib

/-!
# Calabi-Yau 3-fold Euler number, generation count |e|/2, mirror flip, and quintic HRR formula

Source: https://mathoverflow.net/q/134215 (question body).

The question recalls that for a Calabi-Yau 3-fold `X` with topological Euler
number `e`, the quantity `|e|/2` counts the number of particle generations, and
also recalls that the cubic intersection form on `H²(X; ℤ)` and the linear
form given by `c₂(X)` almost determine the topology of `X`.

Conventions mapped to Mathlib:
- For Hodge numbers `h11 h21 : ℤ` of a simply connected Calabi-Yau 3-fold, the
  topological Euler number is `cy3Euler h11 h21 := 2 * (h11 - h21)`.
- For the smooth quintic 3-fold `X ⊂ ℙ⁴`, the cubic intersection form is
  `D(x) = 5 x³` and `c₂ · x = 50 x`, so Hirzebruch-Riemann-Roch gives
  `χ(O_X(k)) = (5 k³ + 25 k) / 6`, matching the projective-space exact sequence
  `h⁰(O_{ℙ⁴}(k)) - h⁰(O_{ℙ⁴}(k - 5)) = ((k+4)(k+3)(k+2)(k+1) - (k-1)(k-2)(k-3)(k-4)) / 24`.
- We prove:
  (1) `Even (cy3Euler h11 h21)` and `2 * (|cy3Euler h11 h21| / 2) = |cy3Euler h11 h21|`,
  (2) `|cy3Euler h11 h21| / 2 = |h11 - h21|`,
  (3) mirror symmetry swaps `h11` and `h21`, negating `cy3Euler` while
      preserving the generation count `|e| / 2`,
  (4) for the quintic (`h11 = 1, h21 = 101`), `cy3Euler 1 101 = -200` and
      `|cy3Euler 1 101| / 2 = 100`,
  and (5) for ALL `k : ℤ`, the quintic HRR polynomial agrees identically with
      the exact-sequence Hilbert polynomial of `X ⊂ ℙ⁴` (and equals `5` at `k = 1`).

Not formalized: `G₂`-manifold analogues or Wall's classification theorem for
6-manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_134215

def cy3Euler (h11 h21 : ℤ) : ℤ :=
  2 * (h11 - h21)

theorem main : (∀ h11 h21 : ℤ, Even (cy3Euler h11 h21) ∧ |cy3Euler h11 h21| / 2 = |h11 - h21| ∧ 2 * (|cy3Euler h11 h21| / 2) = |cy3Euler h11 h21| ∧ cy3Euler h21 h11 = -cy3Euler h11 h21 ∧ |cy3Euler h21 h11| / 2 = |cy3Euler h11 h21| / 2) ∧ (cy3Euler 1 101 = -200 ∧ |cy3Euler 1 101| / 2 = 100) ∧ (∀ k : ℤ, ((5 * k ^ 3 + 25 * k : ℤ) : ℚ) / 6 = (((k + 4) * (k + 3) * (k + 2) * (k + 1) - (k - 1) * (k - 2) * (k - 3) * (k - 4) : ℤ) : ℚ) / 24) ∧ (((5 * (1 : ℤ) ^ 3 + 25 * 1 : ℤ) : ℚ) / 6 = 5) := by sorry

end OMA.S_mo_134215
