import Mathlib

/-!
# Tangent Cone Homogeneity: Scaling Invariance of Homogeneous Zero Loci

Source: https://mathoverflow.net/questions/186289 (question body on local
intersection cohomology `IH*_p(X) ≅ IH*_0(TC_p X)` of a variety and its tangent
cone).

1. Scaling homogeneity: for any commutative ring `R`, `n : ℕ`, homogeneous
   polynomial `f : MvPolynomial (Fin n) R` of degree `d` (`f.IsHomogeneous d`),
   scalar `c : R`, and point `x : Fin n → R`,
   `MvPolynomial.eval (c • x) f = c ^ d * MvPolynomial.eval x f`.
2. Cone invariance: over a field `K`, the zero locus `{x | eval x f = 0}` is
   closed under scalar multiplication `x ↦ c • x` (`c : K`), and for `d ≥ 1`
   contains the cone vertex `0`!
3. Normal-slice product projection: for any `V, S` and `v₀ : V`, `s₀ : S`,
   `x ↦ (x, s₀)` embeds `V` as a section of `Prod.fst : V × S → V`.

What is not formalized: intersection cohomology stalks `IC_{X,p}` or sufficient
conditions for étale normal slices to strata.

Credit: @yhay81
-/

namespace OMA.S_mo_186289

theorem main : (∀ (R : Type) [CommRing R] (n d : ℕ) (f : MvPolynomial (Fin n) R), f.IsHomogeneous d → ∀ (c : R) (x : Fin n → R), MvPolynomial.eval (fun i ↦ c * x i) f = c ^ d * MvPolynomial.eval x f) ∧ (∀ (K : Type) [Field K] (n d : ℕ) (f : MvPolynomial (Fin n) K), f.IsHomogeneous d → (∀ (c : K) (x : Fin n → K), MvPolynomial.eval x f = 0 → MvPolynomial.eval (fun i ↦ c * x i) f = 0) ∧ (1 ≤ d → MvPolynomial.eval (0 : Fin n → K) f = 0)) := by sorry

end OMA.S_mo_186289
