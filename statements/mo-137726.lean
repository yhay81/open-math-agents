import Mathlib

/-!
# Tate–Mumford Period Lattice Pairing and Valuation Matrix Positivity

Source: https://mathoverflow.net/questions/137726 (question body on totally
degenerating abelian varieties `A_K = T_K / Y_K` with period pairing
`Y_K × X_K → 𝔾_{m,K}` over a complete discrete valuation field `K`).

1. Valuation of period pairing: for any additive valuation `v : Kˣ →* Multiplicative ℤ`
   (or `v : G →+ ℤ`), composing a bimultiplicative period pairing
   `q : Y →+ (X →+ G)` with `v` yields a biadditive bilinear form
   `B y x := v (q y x)` on `Y × X` (`B : Y →+ (X →+ ℤ)`).
2. Period quotient compatibility: if `T = Hom(X, Kˣ)` is the torus points and
   `ι : Y →* T` is given by `ι y x := q y x`, then `Set.range ι` is a subgroup
   of `T` (`Y_K ⊆ T_K`), and any `T`-character `x : X` vanishes on `ι(Y)` iff
   `∀ y, q y x = 1`.
3. Polarized symmetry & positivity (`g = rank Y = rank X`): if `S : Matrix (Fin g) (Fin g) ℤ`
   is symmetric and positive definite (`Sᵀ = S`, `∀ u ≠ 0, 0 < u ⬝ᵥ S *ᵥ u`), then
   every nonzero period vector `y : Fin g → ℤ` has strictly positive valuation
   `v(q(y, φ(y))) = y ⬝ᵥ S *ᵥ y > 0`, and `S` is nonsingular (`S.det ≠ 0`).

What is not formalized: Mumford's toroidal compactification construction or
degenerating abelian schemes over `Spec R`.

Credit: @yhay81
-/

namespace OMA.S_mo_137726

theorem main : (∀ (Y X G : Type) [AddCommGroup Y] [AddCommGroup X] [CommGroup G] (q : Y →+ (X →+ Additive G)) (v : G →* Multiplicative ℤ), ∃ B : Y →+ (X →+ ℤ), ∀ y x, B y x = Multiplicative.toAdd (v (Additive.toMul (q y x)))) ∧ (∀ (Y X G : Type) [CommGroup Y] [CommGroup X] [CommGroup G] (q : Y →* (X →* G)), (∃ H : Subgroup (X →* G), ∀ f, f ∈ H ↔ ∃ y : Y, f = q y) ∧ (∀ x : X, (∀ f ∈ MonoidHom.range q, f x = 1) ↔ ∀ y : Y, q y x = 1)) ∧ (∀ (g : ℕ) (S : Matrix (Fin g) (Fin g) ℤ), (∀ u : Fin g → ℤ, u ≠ 0 → 0 < dotProduct u (S.mulVec u)) → S.det ≠ 0) := by sorry

end OMA.S_mo_137726
