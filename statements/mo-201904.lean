import Mathlib

/-!
# Divisor factorization on the hyperelliptic curve y² = x^p + 1 over ℚ

Source: https://mathoverflow.net/q/201904 (question body, Remark 2).

In Remark 2, the author observes that for an odd prime `p`, the hyperelliptic
curve `C_p : y² = x^p + 1` over `ℚ` satisfies the identity `x^p = (y - 1)(y + 1)`,
which produces a `ℚ`-rational `p`-torsion element in its Jacobian `J(C_p)(ℚ)`.

Conventions mapped to Mathlib:
- `R p = MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {Y² - X^p - 1}` is the affine
  coordinate ring of `C_p` over `ℚ`, with `X = MvPolynomial.X 0` and
  `Y = MvPolynomial.X 1`.
- Writing `x, y` for the images of `X, Y` in `R p`, and setting
  `I = Ideal.span {x, y - 1}` and `J = Ideal.span {x, y + 1}`, we prove:
  (1) `(y - 1) * (y + 1) = x ^ p`,
  (2) `I ⊔ J = ⊤` (the ideals are comaximal),
  (3) `I * J = Ideal.span {x}`,
  (4) `Ideal.span {y - 1} = I ^ p` and `Ideal.span {y + 1} = J ^ p`,
  (5) both `I` and `J` are proper ideals (`I ≠ ⊤`, `J ≠ ⊤`),
  (6) on `ℚ`-points, `x = 0` cuts out exactly the two distinct points
      `(0, 1)` and `(0, -1)` on `y² = x^p + 1`.

Not formalized: the open question asking for a smooth projective hyperelliptic
curve over `ℚ` with a Galois subgroup `μ_p² ⊂ J(C)` for general primes `p > 2`,
nor the full Picard-group verification that the ideal class `[I]` has exact
order `p`.

Credit: @yhay81
-/

namespace OMA.S_mo_201904

noncomputable abbrev curveRing (p : ℕ) : Type :=
  MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ p - (1 : MvPolynomial (Fin 2) ℚ)}

noncomputable def cx (p : ℕ) : curveRing p :=
  Ideal.Quotient.mk _ (MvPolynomial.X 0)

noncomputable def cy (p : ℕ) : curveRing p :=
  Ideal.Quotient.mk _ (MvPolynomial.X 1)

theorem main : ∀ (p : ℕ), p.Prime → Odd p → let I : Ideal (curveRing p) := Ideal.span {cx p, cy p - 1}; let J : Ideal (curveRing p) := Ideal.span {cx p, cy p + 1}; (cy p - 1) * (cy p + 1) = cx p ^ p ∧ I ⊔ J = ⊤ ∧ I * J = Ideal.span {cx p} ∧ Ideal.span {cy p - 1} = I ^ p ∧ Ideal.span {cy p + 1} = J ^ p ∧ I ≠ ⊤ ∧ J ≠ ⊤ ∧ (∀ a b : ℚ, b ^ 2 = a ^ p + 1 → a = 0 → b = 1 ∨ b = -1) ∧ ((1 : ℚ) ^ 2 = (0 : ℚ) ^ p + 1 ∧ (-1 : ℚ) ^ 2 = (0 : ℚ) ^ p + 1 ∧ (1 : ℚ) ≠ -1) := by sorry

end OMA.S_mo_201904
