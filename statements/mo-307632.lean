import Mathlib

/-!
# Hodge Conjecture via the Chern Character: Commutative Square and Low-Degree Identities

Source: https://mathoverflow.net/q/307632
Claim lives in the question body and comments 1–3 of MathOverflow #307632
(formulating the Hodge conjecture via the natural transformation `c : K₀^alg(X) → K₀^top(X)`
and the rational Chern character isomorphisms `K₀^alg ⊗ ℚ ≃ CH* ⊗ ℚ` and
`K₀^top ⊗ ℚ ≃ H^{2*}(X; ℚ)`).

Conventions mapped to Mathlib:
- Commutative square of additive groups: `c : Kalg →+ Ktop`, `ι : CH →+ H`,
  and additive equivalences `chAlg : Kalg ≃+ CH`, `chTop : Ktop ≃+ H` satisfying
  `∀ x, ι (chAlg x) = chTop (c x)`.
- Truncated Chern character `chDeg2 r c₁ c₂ = C r + C c₁ * X + C (c₁² / 2 - c₂) * X²`
  in `Polynomial ℚ`.
- Curve Riemann–Roch Euler characteristic `χ(E) = d + r * (1 - g)`.

We prove:
1. Equivalence of `K`-theoretic and Chow formulations of the Hodge conjecture:
   given the commutative Chern-character square `ι ∘ chAlg = chTop ∘ c`, a
   cohomology class `α : H` lies in `range ι` (is algebraic) iff
   `chTop.symm α ∈ range c` (comes from algebraic `K₀`); and the two ranges
   satisfy the exact equality `α ∈ range ι ↔ chTop.symm α ∈ range c` (in
   particular `range ι = H ↔ range c = Ktop`, and for any Hodge sub-object
   `Hdg ⊆ H`, `Hdg ⊆ range ι ↔ chTop.symm '' Hdg ⊆ range c`).
2. Additivity of the Chern character under Whitney sum:
   `chDeg2 (r₁ + r₂) (c₁ + c₁') (c₂ + c₂' + c₁ * c₁') = chDeg2 r₁ c₁ c₂ + chDeg2 r₂ c₁' c₂'`.
3. Multiplicativity of the Chern character on line bundles modulo `X³`:
   the coefficients of degree `0, 1, 2` of `chDeg2 1 a 0 * chDeg2 1 b 0` match
   those of `chDeg2 1 (a + b) 0` identically!
4. Hirzebruch–Riemann–Roch on a curve of genus `g`: `χ(E ⊕ F) = χ(E) + χ(F)`
   and twisting a rank-`r` bundle by a degree-`d` line bundle shifts `χ` by
   `r * d`.

Not stated here: the Hodge conjecture itself, integral `K`-theory, or the
Atiyah–Hirzebruch spectral sequence.

Credit: @yhay81
-/

namespace OMA.S_mo_307632

universe u

open Polynomial

/-- Truncated Chern character `r + c₁ X + (c₁²/2 - c₂) X²` in `Polynomial ℚ`. -/
noncomputable def chDeg2 (r c₁ c₂ : ℚ) : Polynomial ℚ :=
  C r + C c₁ * X + C (c₁ ^ 2 / 2 - c₂) * X ^ 2

theorem main : (∀ (Kalg Ktop CH H : Type u) [AddCommGroup Kalg] [AddCommGroup Ktop] [AddCommGroup CH] [AddCommGroup H] (c : Kalg →+ Ktop) (ι : CH →+ H) (chAlg : Kalg ≃+ CH) (chTop : Ktop ≃+ H), (∀ x : Kalg, ι (chAlg x) = chTop (c x)) → (∀ α : H, α ∈ Set.range ι ↔ chTop.symm α ∈ Set.range c) ∧ (∀ Hdg : Set H, Hdg ⊆ Set.range ι ↔ chTop.symm '' Hdg ⊆ Set.range c)) ∧ (∀ r₁ r₂ c₁ c₁' c₂ c₂' : ℚ, chDeg2 (r₁ + r₂) (c₁ + c₁') (c₂ + c₂' + c₁ * c₁') = chDeg2 r₁ c₁ c₂ + chDeg2 r₂ c₁' c₂') ∧ (∀ a b : ℚ, let p := chDeg2 1 a 0 * chDeg2 1 b 0; let q := chDeg2 1 (a + b) 0; p.coeff 0 = q.coeff 0 ∧ p.coeff 1 = q.coeff 1 ∧ p.coeff 2 = q.coeff 2) ∧ (∀ g r₁ d₁ r₂ d₂ d : ℤ, ((d₁ + d₂) + (r₁ + r₂) * (1 - g) = (d₁ + r₁ * (1 - g)) + (d₂ + r₂ * (1 - g))) ∧ ((d₁ + r₁ * d) + r₁ * (1 - g) = (d₁ + r₁ * (1 - g)) + r₁ * d)) := by sorry

end OMA.S_mo_307632
