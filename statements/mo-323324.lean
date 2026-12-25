import Mathlib

/-!
# The First Weyl Algebra, Symplectic-de Rham Hodge Star, and Formal Poincare Lemma

Source: https://mathoverflow.net/q/323324
The question studies the Hochschild homology of differential operators D_X on a smooth affine
variety X (and on the formal disc Δ), its order filtration with E^1-page HH(O(T^* X)), the
Poisson differential induced by the symplectic form π on T^* X, and comment [0] notes that the
symplectic volume form induces a Hodge star intertwining the Poisson differential and the de Rham
differential.

This formalization states over any field k of characteristic 0:
1. The first Weyl algebra D_1(k) represented faithfully in End_k(k[X]) via multiplication by X
   and formal differentiation ∂ = Polynomial.derivative:
   - Canonical commutation relation [∂, x] = 1, plus [∂, x^m] = m x^{m-1} and [∂^r, x] = r ∂^{r-1}.
   - Linear independence of the PBW monomials { x^i ∘ ∂^j | i, j : ℕ } in End_k(k[X]).
   - Trivial center (HH^0(D_1, D_1) = k): any operator in the span of {x^i ∘ ∂^j} commuting with
     both x and ∂ is a scalar multiple of id.
2. Principal-symbol Poisson bracket on O(T^* A^1) = k[x, ξ]: the canonical Poisson bracket
   {f, g} = ∂_ξ f * ∂_x g - ∂_x f * ∂_ξ g is skew-symmetric, a biderivation, satisfies the Jacobi
   identity, and satisfies {ξ, x} = 1 (matching [∂, x] = 1).
3. Algebraic de Rham complex (d_0, d_1) and symplectic Poisson complex (δ_2, δ_1) on k[x, ξ]:
   d_1 ∘ d_0 = 0, δ_1 ∘ δ_2 = 0, and the symplectic Hodge star ⋆_0 = id, ⋆_1(f, g) = (g, -f),
   ⋆_2 = id satisfies ⋆_1^2 = -id, ⋆_1 ∘ d_0 = δ_2 ∘ ⋆_2, and ⋆_0 ∘ d_1 = δ_1 ∘ ⋆_1.
4. Formal Poincare lemma on k[x, ξ]: H^0 = k (ker d_0 = constants), H^1 = 0 (ker d_1 = im d_0),
   and H^2 = 0 (im d_1 = ⊤), yielding the corresponding Poisson homology H_2 = k, H_1 = 0,
   H_0 = 0.

Not formalized: higher-dimensional varieties X, general spectral sequence degeneration at E^2,
or Wodzicki's theorem for non-affine smooth varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_323324

/-- Multiplication by `X` as a `k`-linear endomorphism of `k[X]`. -/
noncomputable def weylX (k : Type) [Field k] : Polynomial k →ₗ[k] Polynomial k :=
  LinearMap.mulLeft k Polynomial.X

/-- Formal differentiation `∂` as a `k`-linear endomorphism of `k[X]`. -/
noncomputable def weylD (k : Type) [Field k] : Polynomial k →ₗ[k] Polynomial k :=
  (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k)

/-- Partial derivative with respect to variable `i : Fin 2` on `k[x, ξ]`. -/
noncomputable def pderiv2 (k : Type) [Field k] (i : Fin 2) :
    MvPolynomial (Fin 2) k →ₗ[k] MvPolynomial (Fin 2) k :=
  (MvPolynomial.pderiv i).toLinearMap

/-- Canonical symplectic Poisson bracket `{f, g} = ∂_ξ f * ∂_x g - ∂_x f * ∂_ξ g` on `k[x, ξ]`. -/
noncomputable def sympBracket (k : Type) [Field k] (f g : MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 2) k :=
  pderiv2 k 1 f * pderiv2 k 0 g - pderiv2 k 0 f * pderiv2 k 1 g

theorem main : ∀ (k : Type) [Field k] [CharZero k], (let x := weylX k; let d := weylD k; (d.comp x - x.comp d = LinearMap.id) ∧ (∀ m : ℕ, d.comp (x ^ m) - (x ^ m).comp d = (m : k) • (x ^ (m - 1))) ∧ (∀ r : ℕ, (d ^ r).comp x - x.comp (d ^ r) = (r : k) • (d ^ (r - 1))) ∧ (∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → k), (∑ p ∈ s, c p • (x ^ p.1 * d ^ p.2) = 0) → ∀ p ∈ s, c p = 0) ∧ (∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → k), let P := ∑ p ∈ s, c p • (x ^ p.1 * d ^ p.2); P.comp x = x.comp P → P.comp d = d.comp P → ∃ r : k, P = r • LinearMap.id)) ∧ (let P2 := MvPolynomial (Fin 2) k; (sympBracket k (MvPolynomial.X 1) (MvPolynomial.X 0) = 1) ∧ (∀ f g : P2, sympBracket k f g = -sympBracket k g f) ∧ (∀ f g h : P2, sympBracket k f (g * h) = sympBracket k f g * h + g * sympBracket k f h) ∧ (∀ f g h : P2, sympBracket k f (sympBracket k g h) + sympBracket k g (sympBracket k h f) + sympBracket k h (sympBracket k f g) = 0)) ∧ (let P2 := MvPolynomial (Fin 2) k; let d0 : P2 → P2 × P2 := fun f => (pderiv2 k 0 f, pderiv2 k 1 f); let d1 : P2 × P2 → P2 := fun p => pderiv2 k 0 p.2 - pderiv2 k 1 p.1; let δ2 : P2 → P2 × P2 := fun h => (pderiv2 k 1 h, -pderiv2 k 0 h); let δ1 : P2 × P2 → P2 := fun p => pderiv2 k 0 p.1 + pderiv2 k 1 p.2; let star1 : P2 × P2 → P2 × P2 := fun p => (p.2, -p.1); (∀ f : P2, d1 (d0 f) = 0) ∧ (∀ h : P2, δ1 (δ2 h) = 0) ∧ (∀ p : P2 × P2, star1 (star1 p) = -p) ∧ (∀ f : P2, star1 (d0 f) = δ2 f) ∧ (∀ p : P2 × P2, d1 p = δ1 (star1 p)) ∧ (∀ f : P2, d0 f = 0 ↔ ∃ c : k, f = MvPolynomial.C c) ∧ (∀ p : P2 × P2, d1 p = 0 → ∃ f : P2, d0 f = p) ∧ (∀ h : P2, ∃ p : P2 × P2, d1 p = h) ∧ (∀ h : P2, δ2 h = 0 ↔ ∃ c : k, h = MvPolynomial.C c) ∧ (∀ p : P2 × P2, δ1 p = 0 → ∃ h : P2, δ2 h = p) ∧ (∀ f : P2, ∃ p : P2 × P2, δ1 p = f)) := by sorry

end OMA.S_mo_323324
