import Mathlib

/-!
# Canonical Shifted Poisson Brackets on `T*[k] ℝ^n` and Graded Derivations

Source: https://mathoverflow.net/questions/194023

MathOverflow question 194023 recalls the Hochschild-Kostant-Rosenberg (HKR)
theorem identifying the Hochschild cochain complex `C^*(C^∞(M))` (with its
Gerstenhaber bracket) with the graded algebra of multivector fields
`C^∞(T^*[1] M)` equipped with the canonical degree `-1` Poisson
(Schouten-Nijenhuis) bracket, and asks for the analogous model for arbitrary
shifts `T^*[k] M` (which carries a canonical degree `-k` Poisson bracket,
making it a `P_{k+1}`-algebra; see the comment citing Calaque-Willwacher).

This statement formalizes the exact algebraic polynomial models of the
canonical shifted Poisson brackets and graded derivation brackets over any
commutative ring `R` and dimension `n : ℕ`:
1. Odd shift `k = 1` (polynomial multivector fields on `ℝ^n`, i.e.,
   `PolyVec R n := Finset (Fin n) → MvPolynomial (Fin n) R` with wedge product
   `wedge` weighted by the Koszul inversion sign):
   - `wedge` is associative, unital, and graded-commutative
     (`P ∧ Q = (-1)^{|P||Q|} Q ∧ P` on homogeneous elements).
   - The canonical degree `-1` Poisson (Schouten-Nijenhuis) bracket
     `schouten P Q := ∑ i, (∂_xᵢ P ∧ ∂_ξᵢ Q + (-1)^{|P|} ∂_ξᵢ P ∧ ∂_xᵢ Q)`
     is homogeneous of degree `|P| + |Q| - 1` and satisfies the exact `P_2`
     (Gerstenhaber) axioms on homogeneous elements:
     - graded skew-symmetry: `{Q, P} = -(-1)^{(|P|-1)(|Q|-1)} {P, Q}`,
     - graded Leibniz rule: `{P, Q ∧ R} = {P, Q} ∧ R + (-1)^{(|P|-1)|Q|} Q ∧ {P, R}`,
     - graded Jacobi identity: `{P, {Q, R}} = {{P, Q}, R} + (-1)^{(|P|-1)(|Q|-1)} {Q, {P, R}}`,
     and satisfies `{xᵢ, ξⱼ} = δᵢⱼ` (with `{f, g} = 0` on degree-0 functions).
2. Even shift `k` (polynomial functions on `T^*[k] ℝ^n`, modeled by
   `MvPolynomial (Fin n ⊕ Fin n) R` with base coordinates `xᵢ = inl i` of
   degree `0` and fiber coordinates `pᵢ = inr i` of degree `k`):
   - The canonical bracket `{f, g} := ∑ i, (∂_xᵢ f · ∂_pᵢ g - ∂_pᵢ f · ∂_xᵢ g)`
     satisfies skew-symmetry, the Leibniz rule, the Jacobi identity, and
     `{xᵢ, pⱼ} = δᵢⱼ`.
What is not stated: the smooth HKR quasi-isomorphism for general manifolds `M`,
`E_k`-operads, `L_∞`-formality morphisms, graded derivation commutators, or the
Calaque-Willwacher `E_k`-HKR theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_194023

open BigOperators

universe u

/-- Polynomial multivector fields on `ℝ^n`, modeled as `Finset (Fin n) → MvPolynomial (Fin n) R`. -/
abbrev PolyVec (R : Type u) [CommRing R] (n : ℕ) :=
  Finset (Fin n) → MvPolynomial (Fin n) R

/-- Inversion count `#{ (a, b) ∈ I × J | b < a }`. -/
def invCount {n : ℕ} (I J : Finset (Fin n)) : ℕ :=
  ((I ×ˢ J).filter fun p => p.2 < p.1).card

/-- Koszul sign `(-1)^{invCount I J}` in `R`. -/
def koszul {R : Type u} [CommRing R] {n : ℕ} (I J : Finset (Fin n)) : R :=
  (-1 : R) ^ invCount I J

/-- Sign `(-1)^{#{ a ∈ I | a < i }}` for removing/inserting `i` on the left of `I`. -/
def leftSign {R : Type u} [CommRing R] {n : ℕ} (i : Fin n) (I : Finset (Fin n)) : R :=
  (-1 : R) ^ (I.filter fun a => a < i).card

/-- Monomial multivector `f · ξ_I`. -/
noncomputable def monoPV {R : Type u} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin n) R) (I : Finset (Fin n)) : PolyVec R n :=
  fun K => if K = I then f else 0

/-- Wedge product on `PolyVec R n`. -/
noncomputable def wedge {R : Type u} [CommRing R] {n : ℕ} (P Q : PolyVec R n) : PolyVec R n :=
  fun K => ∑ I ∈ K.powerset, koszul (R := R) I (K \ I) • (P I * Q (K \ I))

/-- Coordinate derivative `∂/∂x_i` on `PolyVec R n`. -/
noncomputable def dx {R : Type u} [CommRing R] {n : ℕ} (i : Fin n) (P : PolyVec R n) : PolyVec R n :=
  fun K => MvPolynomial.pderiv i (P K)

/-- Left odd derivative `∂_L/∂ξ_i` on `PolyVec R n`. -/
noncomputable def dxi {R : Type u} [CommRing R] {n : ℕ} (i : Fin n) (P : PolyVec R n) : PolyVec R n :=
  fun K => if i ∈ K then 0 else leftSign (R := R) i K • P (insert i K)

/-- Homogeneity of a polynomial multivector field in degree `p : ℕ`. -/
def IsHomPV {R : Type u} [CommRing R] {n : ℕ} (p : ℕ) (P : PolyVec R n) : Prop :=
  ∀ I : Finset (Fin n), I.card ≠ p → P I = 0

/-- Homogeneous-degree Schouten-Nijenhuis bracket for `P` of degree `p`. -/
noncomputable def schoutenH {R : Type u} [CommRing R] {n : ℕ} (p : ℕ) (P Q : PolyVec R n) : PolyVec R n :=
  fun K => ∑ i : Fin n,
    (wedge (dx i P) (dxi i Q) K + (-1 : R) ^ p • wedge (dxi i P) (dx i Q) K)

/-- Canonical even-shifted Poisson bracket on `MvPolynomial (Fin n ⊕ Fin n) R`. -/
noncomputable def evenPoisson {R : Type u} [CommRing R] {n : ℕ}
    (f g : MvPolynomial (Fin n ⊕ Fin n) R) : MvPolynomial (Fin n ⊕ Fin n) R :=
  ∑ i : Fin n,
    (MvPolynomial.pderiv (Sum.inl i) f * MvPolynomial.pderiv (Sum.inr i) g -
     MvPolynomial.pderiv (Sum.inr i) f * MvPolynomial.pderiv (Sum.inl i) g)

/-- Standard unit vector in `PolyVec R n`. -/
noncomputable def pvOne (R : Type u) [CommRing R] (n : ℕ) : PolyVec R n :=
  monoPV 1 ∅

/-- Base coordinate `x_i` in `PolyVec R n`. -/
noncomputable def pvX {R : Type u} [CommRing R] {n : ℕ} (i : Fin n) : PolyVec R n :=
  monoPV (MvPolynomial.X i) ∅

/-- Fiber odd coordinate `ξ_i = ∂/∂x_i` in `PolyVec R n`. -/
noncomputable def pvXi {R : Type u} [CommRing R] {n : ℕ} (i : Fin n) : PolyVec R n :=
  monoPV 1 {i}

theorem main : ∀ (R : Type u) [CommRing R] (n : ℕ), (∀ P Q S : PolyVec R n, wedge (wedge P Q) S = wedge P (wedge Q S) ∧ wedge (pvOne R n) P = P ∧ wedge P (pvOne R n) = P) ∧ (∀ (p q : ℕ) (P Q : PolyVec R n), IsHomPV p P → IsHomPV q Q → wedge P Q = ((-1 : R) ^ (p * q)) • wedge Q P) ∧ (∀ (p q : ℕ) (P Q : PolyVec R n), IsHomPV p P → IsHomPV q Q → IsHomPV (p + q - 1) (schoutenH p P Q) ∧ (0 < p + q → schoutenH q Q P = (-((-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs)) • schoutenH p P Q)) ∧ (∀ (p q r : ℕ) (P Q S : PolyVec R n), IsHomPV p P → IsHomPV q Q → IsHomPV r S → schoutenH p P (wedge Q S) = wedge (schoutenH p P Q) S + ((-1 : R) ^ (((p : ℤ) - 1) * (q : ℤ)).natAbs) • wedge Q (schoutenH p P S) ∧ schoutenH p P (schoutenH q Q S) = schoutenH (p + q - 1) (schoutenH p P Q) S + ((-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs) • schoutenH q Q (schoutenH p P S)) ∧ (∀ i j : Fin n, schoutenH 0 (pvX (R := R) i) (pvXi j) = if i = j then pvOne R n else 0) ∧ (∀ f g h : MvPolynomial (Fin n ⊕ Fin n) R, evenPoisson g f = -evenPoisson f g ∧ evenPoisson f (g * h) = evenPoisson f g * h + g * evenPoisson f h ∧ evenPoisson f (evenPoisson g h) = evenPoisson (evenPoisson f g) h + evenPoisson g (evenPoisson f h)) ∧ (∀ i j : Fin n, evenPoisson (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) R) (MvPolynomial.X (Sum.inr j)) = if i = j then 1 else 0) := by sorry

end OMA.S_mo_194023
