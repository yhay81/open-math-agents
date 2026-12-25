import Mathlib

/-!
# Primary decomposition and non-reduced structure of the curve V(x, s²u)

Source: https://mathoverflow.net/q/468848 (question body).

The question blows up the locally complete intersection curve
`C = V(x, s²u) ⊂ (ℙ¹)³`, which consists of the reduced line `C₀ = V(x, u)`
meeting the thickened branch `V(x, s²)` at a fat point `V(x, s, u)`.

Conventions mapped to Mathlib:
- Working in the affine chart `R = MvPolynomial (Fin 3) ℂ` with coordinates
  `x = X 0`, `s = X 1`, `u = X 2`, set `I = Ideal.span {x, s² * u}`,
  `I₁ = Ideal.span {x, s²}`, and `I₂ = Ideal.span {x, u}`.
- We prove: (1) `I = I₁ ⊓ I₂` (the exact ideal intersection decomposition),
  (2) `I₁.radical = Ideal.span {x, s}` and `I₂.radical = Ideal.span {x, u}`,
  (3) `I.radical = Ideal.span {x, s * u}`,
  (4) `(I₁ ⊔ I₂).radical = Ideal.span {x, s, u}` (the intersection point),
  and (5) `s ∉ I₁` and `s ∈ I₁.radical` (showing the branch `V(x, s²)` is
  genuinely non-reduced).

Not formalized: the blow-up `Bl_C (ℙ¹)³`, its nodal singularity structure, or
the question of defining the intermediate Jacobian of this singular threefold.

Credit: @yhay81
-/

namespace OMA.S_mo_468848

noncomputable abbrev x : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0
noncomputable abbrev s : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1
noncomputable abbrev u : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2

theorem main : let I : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {x, s ^ 2 * u}; let I₁ : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {x, s ^ 2}; let I₂ : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {x, u}; I = I₁ ⊓ I₂ ∧ I₁.radical = Ideal.span {x, s} ∧ I₂.radical = Ideal.span {x, u} ∧ I.radical = Ideal.span {x, s * u} ∧ (I₁ ⊔ I₂).radical = Ideal.span {x, s, u} ∧ s ∉ I₁ ∧ s ∈ I₁.radical := by sorry

end OMA.S_mo_468848
