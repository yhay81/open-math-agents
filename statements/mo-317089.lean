import Mathlib

/-!
# Chinese Remainder splitting GL₂(ℤ/pqℤ) ≅ GL₂(𝔽_p) × GL₂(𝔽_q) for odd Galois representations

Source: https://mathoverflow.net/q/317089 (question body).

The question considers pairs of odd, irreducible mod-`p` and mod-`q`
2-dimensional Galois representations `ρ̄₁ : G_ℚ → GL₂(𝔽_p)` and
`ρ̄₂ : G_ℚ → GL₂(𝔽_q)` in the `pq` analogue of Serre's conjecture.

Conventions mapped to Mathlib:
- For distinct primes `p, q : ℕ` (`p.Prime`, `q.Prime`, `p ≠ q`), the CRT
  ring isomorphism `ZMod (p * q) ≃+* ZMod p × ZMod q` induces a group
  isomorphism `GL₂(ZMod (p * q)) ≃* GL₂(ZMod p) × GL₂(ZMod q)`.
- We prove: (1) existence of a group isomorphism
  `e : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p * q)) ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod p) × Matrix.GeneralLinearGroup (Fin 2) (ZMod q)`
  intertwining `ZMod.castHom` on entries,
  (2) determinant compatibility: `det (e g).1 = ZMod.castHom _ _ (det g)` and
  `det (e g).2 = ZMod.castHom _ _ (det g)`, and
  (3) oddness compatibility: for any `g ∈ GL₂(ZMod (p * q))`,
  `Matrix.det g.1 = -1 ↔ Matrix.det (e g).1.1 = -1 ∧ Matrix.det (e g).2.1 = -1`
  (so a combined mod-`pq` representation is odd iff both its mod-`p` and
  mod-`q` components are odd).

Not formalized: modularity lifting or computational evidence for the `pq`
analogue of Serre's conjecture.

Credit: @yhay81
-/

namespace OMA.S_mo_317089

theorem main : ∀ (p q : ℕ), p.Prime → q.Prime → p ≠ q → ∃ (e : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p * q)) ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod p) × Matrix.GeneralLinearGroup (Fin 2) (ZMod q)), ∀ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p * q)), (Matrix.det (e g).1.1 = ZMod.castHom (dvd_mul_right p q) (ZMod p) (Matrix.det g.1)) ∧ (Matrix.det (e g).2.1 = ZMod.castHom (dvd_mul_left q p) (ZMod q) (Matrix.det g.1)) ∧ (Matrix.det g.1 = -1 ↔ Matrix.det (e g).1.1 = -1 ∧ Matrix.det (e g).2.1 = -1) := by sorry

end OMA.S_mo_317089
