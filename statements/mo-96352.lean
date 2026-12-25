import Mathlib

/-!
# Local Class Field Theory Reciprocity Uniqueness and Lubin–Tate Polynomials

Source: https://mathoverflow.net/questions/96352 (question body comparing the
Lubin–Tate and cohomological approaches to local CFT, noting both reciprocity maps
agree because they match on units and send a uniformizer to Frobenius).

1. Uniqueness of the local reciprocity map: for any multiplicative group `Kˣ`
   equipped with a surjective additive valuation `v : Kˣ →+ Additive ℤ` and a
   uniformizer `π : Kˣ` (`v π = Additive.ofMul 1`), any two group homomorphisms
   `r₁, r₂ : Kˣ →* G` that agree on the unit subgroup `ker v` and satisfy
   `r₁ π = r₂ π` are equal everywhere (`r₁ = r₂`).
2. Lubin–Tate Frobenius congruence: for any commutative ring `R`, element `π : R`,
   and `q : ℕ` (`2 ≤ q`), let `f : Polynomial R := C π * X + X ^ q`. Then:
   - `f.eval 0 = 0` and `f.derivative.eval 0 = π`,
   - reducing modulo `Ideal.span {π}` gives `f ≡ X ^ q (mod π)`
     (`Polynomial.map (Ideal.Quotient.mk (Ideal.span {π})) f = X ^ q`).

What is not formalized: constructing the Lubin–Tate formal group law, Galois
cohomology reciprocity, or the isomorphism `Kˣ^∧ ≅ Gal(K^ab/K)`.

Credit: @yhay81
-/

namespace OMA.S_mo_96352

theorem main : (∀ (K G : Type) [CommGroup K] [Group G] (v : K →* Multiplicative ℤ) (π : K), v π = Multiplicative.ofAdd 1 → ∀ r₁ r₂ : K →* G, (∀ u : K, v u = 1 → r₁ u = r₂ u) → r₁ π = r₂ π → r₁ = r₂) ∧ (∀ (R : Type) [CommRing R] (π : R) (q : ℕ), 2 ≤ q → let f : Polynomial R := Polynomial.C π * Polynomial.X + Polynomial.X ^ q; f.eval 0 = 0 ∧ f.derivative.eval 0 = π ∧ Polynomial.map (Ideal.Quotient.mk (Ideal.span {π})) f = Polynomial.X ^ q) := by sorry

end OMA.S_mo_96352
