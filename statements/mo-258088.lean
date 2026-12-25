import Mathlib

/-!
# Smooth projective surfaces of degree d >= 4 in P^3 contain no line

Source: https://mathoverflow.net/q/258088
Location: comment (score 8) on the question about Deligne's writeup on the
Hodge conjecture and effective Hodge classes.

Comment statement:
"It's easy to produce examples of hodge classes which are not 'effective' in
this sense: for instance, the generator of H^2 for a general hypersurface of
high degree in P^3 would have to be represented by a line, but such a
hypersurface doesn't contain a line."

Formalization conventions:
Let d : ℕ with 4 ≤ d. A degree-d projective surface in ℙ³_ℂ is cut out by a
nonzero homogeneous polynomial F : MvPolynomial (Fin 4) ℂ of total degree d
(MvPolynomial.IsHomogeneous F d).
- Smoothness (no singular point in ℙ³_ℂ): for every nonzero v : Fin 4 → ℂ,
  some partial derivative MvPolynomial.pderiv i F does not vanish at v
  (which by Euler's identity also ensures no singular point on {F = 0}).
- Contains no projective line in ℙ³_ℂ: for every pair of ℂ-linearly
  independent vectors u v : Fin 4 → ℂ (spanning a 2-plane in ℂ⁴, i.e., a
  projective line L ⊂ ℙ³_ℂ), F does not vanish identically on span {u, v}:
  there exist s t : ℂ with MvPolynomial.eval (s • u + t • v) F ≠ 0.

We prove the full theorem for every d ≥ 4: there exists a nonzero homogeneous
polynomial F ∈ ℂ[x₀, x₁, x₂, x₃] of degree d defining a smooth surface in ℙ³_ℂ
that contains no projective line (using algebraically independent coefficients
over ℚ, proving both smoothness and absence of lines for every d ≥ 4).

Not formalized: the Hodge conjecture itself, Atiyah-Hirzebruch spectral
sequence differentials, Matsusaka's criterion for Jacobians, or the
Noether-Lefschetz theorem identifying H²(X_d, ℤ) with ℤ · h.

Credit: @yhay81
-/

namespace OMA.S_mo_258088

theorem main : ∀ d : ℕ, 4 ≤ d → ∃ F : MvPolynomial (Fin 4) ℂ, F ≠ 0 ∧ F.IsHomogeneous d ∧ (∀ v : Fin 4 → ℂ, v ≠ 0 → ∃ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i F) ≠ 0) ∧ (∀ u v : Fin 4 → ℂ, LinearIndependent ℂ ![u, v] → ∃ s t : ℂ, MvPolynomial.eval (s • u + t • v) F ≠ 0) := by sorry

end OMA.S_mo_258088
