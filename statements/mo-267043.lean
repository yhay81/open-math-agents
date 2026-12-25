import Mathlib

/-!
# Conjugation of Derivations (Algebraic Core of Lehn's Commutator Formula)

Source: https://mathoverflow.net/questions/267043 (question body recalling
Lehn's formula `c(F) · q₁(α) · c(F)⁻¹ = ∑ C(r - k, ν) q₁^(ν)(c_k(F) α)` for the
Todd/Chern class operators on Hilbert schemes of points on a surface).

1. Exponential/unit conjugation of a derivation: for any commutative ring `R`,
   derivation `D : Derivation R A A` (into a commutative `R`-algebra `A`), and
   unit `u : Aˣ`, conjugating `D` by left multiplication `L_u : a ↦ u * a` gives
   `(u : A) * D ((u⁻¹ : Aˣ) * a) = D a - (u⁻¹ : Aˣ) * (D u) * a`
   (the logarithmic-derivative shift `L_u ∘ D ∘ L_u⁻¹ = D - L_{dlog u}`!).
2. Higher-order binomial/Leibniz formula: for any derivation `D : Derivation R A A`,
   `D ^ n` obeys the exact Leibniz rule
   `(D^[n]) (a * b) = ∑ k ∈ Finset.range (n + 1), Nat.choose n k • ((D^[k] a) * (D^[n - k] b))`
   (producing the binomial coefficients in Lehn's commutator!).

What is not formalized: Nakajima Heisenberg operators on `⊕ H^*(S^{[n]})` or
computing the conjugation `td · q₁(α) · td⁻¹` explicitly.

Credit: @yhay81
-/

namespace OMA.S_mo_267043

theorem main : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A), (∀ (u : Aˣ) (a : A), (u : A) * D ((↑u⁻¹ : A) * a) = D a - (↑u⁻¹ : A) * D (u : A) * a) ∧ (∀ (n : ℕ) (a b : A), D^[n] (a * b) = ∑ k ∈ Finset.range (n + 1), Nat.choose n k • (D^[k] a * D^[n - k] b)) := by sorry

end OMA.S_mo_267043
