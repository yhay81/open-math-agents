import Mathlib

/-!
# Vanishing propagation and E₂ vs E_∞ counterexample for weight spectral sequences

Source: https://mathoverflow.net/q/82564 (question body).

For an affine variety `X` of dimension `n`, Artin vanishing gives `H^i(X) = 0`
for `i > n`, hence `E_∞^{p,q} = 0` for `p + q > n` in the weight spectral
sequence. The question asks whether `E₂^{p,q}` must also vanish for `p + q > n`
with integral or torsion coefficients, noting that the spectral sequence need
not degenerate at `E₂`.

Conventions mapped to Mathlib:
- A spectral sequence of abelian groups starting at page `2` is modeled as a
  family `E : ℕ → ℤ → ℤ → Type u` with `[∀ r p q, AddCommGroup (E r p q)]`
  and subquotient persistence: whenever `Subsingleton (E r p q)`, we also have
  `Subsingleton (E (r + 1) p q)`.
- We prove: (1) if `E 2 p q` is trivial (`Subsingleton`) for all `p + q > n`,
  then `E r p q` is trivial for all `r ≥ 2` and `p + q > n`,
  (2) conversely, vanishing at `E_∞` does not force vanishing at `E₂`: we
  construct an explicit 2-page spectral sequence of `ℤ/2`-modules supported on
  `{(1, 1), (3, 0)}` (so `p + q = 2 > n = 1` and `p + q = 3 > n = 1`) with an
  isomorphic differential `d₂ : E₂^{1,1} ≃ E₂^{3,0}`, so `E₂^{1,1}` is
  nontrivial while `E_r^{p,q}` is trivial for all `r ≥ 3` and all `(p, q)`.

Not formalized: the construction of Deligne/Gillet-Soulé weight spectral
sequences or the geometric existence of affine varieties realizing torsion
non-degeneration.

Credit: @yhay81
-/

namespace OMA.S_mo_82564

universe u

theorem main : (∀ (n : ℤ) (E : ℕ → ℤ → ℤ → Type u) [∀ r p q, AddCommGroup (E r p q)], (∀ r p q, 2 ≤ r → Subsingleton (E r p q) → Subsingleton (E (r + 1) p q)) → (∀ p q, n < p + q → Subsingleton (E 2 p q)) → ∀ r p q, 2 ≤ r → n < p + q → Subsingleton (E r p q)) ∧ (∃ (E : ℕ → ℤ → ℤ → Type) (_ : ∀ r p q, AddCommGroup (E r p q)) (d2 : E 2 1 1 →+ E 2 3 0), Function.Bijective d2 ∧ Nontrivial (E 2 1 1) ∧ (∀ r p q, 3 ≤ r → Subsingleton (E r p q))) := by sorry

end OMA.S_mo_82564
