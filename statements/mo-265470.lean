import Mathlib

/-!
# Formal Deformation Theory over `𝔽_p`: Frobenius, Square-Zero Extensions, and Derivations

Source: https://mathoverflow.net/q/265470
Claim lives in the question body of MathOverflow #265470 (asking for a small
model of formal `E_∞` moduli problems over `k = 𝔽_p`, comparing commutative
algebras with Steenrod/Frobenius operations against char-0 dg Lie algebras).

Conventions mapped to Mathlib:
- Prime `p` (`Fact (Nat.Prime p)`), finite field `ZMod p`, and char-`p`
  commutative rings `R`.
- Augmented `k`-algebra: `ε : A →ₐ[k] k` (automatically split by `Algebra.ofId k A`).
- Infinitesimal deformation / square-zero extension: `m : A →ₐ[k] B` with
  `∀ x ∈ m.ker, ∀ y ∈ m.ker, x * y = 0`.
- `k`-derivations `Derivation k A A` with commutator bracket `[d₁, d₂] = d₁ ∘ d₂ - d₂ ∘ d₁`.

We prove:
1. Characteristic-`p` obstruction to char-0 exponential/divided powers:
   `((Nat.factorial p : ℕ) : ZMod p) = 0`, while Frobenius `x ↦ x ^ p` is a
   genuine ring endomorphism `(x + y)^p = x^p + y^p`, `(x * y)^p = x^p * y^p`,
   `1^p = 1` in every char-`p` commutative ring.
2. Augmented splitting: for every augmented `k`-algebra `ε : A →ₐ[k] k`, every
   `a : A` decomposes uniquely as `a = algebraMap k A c + n` with `c : k` and
   `n ∈ RingHom.ker ε.toRingHom` (specifically `c = ε a`, `n = a - algebraMap k A (ε a)`).
3. Square-zero vanishing of Frobenius: if `I : Ideal A` satisfies `∀ x ∈ I, ∀ y ∈ I, x * y = 0`,
   then `∀ x ∈ I, x ^ p = 0` for every prime `p`.
4. Infinitesimal automorphisms = derivations: for a square-zero ideal `I` (`x * y = 0`
   for `x, y ∈ I`) and a `k`-linear map `d : A →ₗ[k] A` with image in `I`,
   `s a = a + d a` is a `k`-algebra endomorphism of `A` iff `d` satisfies the
   Leibniz rule `d (a * b) = a * d b + d a * b` (and `d 1 = 0`).
5. Commutator Lie bracket on `k`-linear endomorphisms: `[d₁, d₂] = d₁ ∘ d₂ - d₂ ∘ d₁`
   is alternating (`[d, d] = 0`), antisymmetric (`[d₁, d₂] = -[d₂, d₁]`), and
   satisfies the Jacobi identity.

Not stated here: Lurie's equivalence of `∞`-categories between formal `E_∞`
moduli problems over `𝔽_p` and augmented `E_∞`-algebras or `p`-restricted partition
Lie algebras.

Credit: @yhay81
-/

namespace OMA.S_mo_265470

universe u v

/-- Commutator bracket on `k`-linear endomorphisms. -/
def commBracket {k : Type u} {A : Type v} [CommRing k] [AddCommGroup A] [Module k A]
    (d₁ d₂ : A →ₗ[k] A) : A →ₗ[k] A :=
  d₁.comp d₂ - d₂.comp d₁

theorem main : (∀ (p : ℕ) [Fact (Nat.Prime p)] (R : Type u) [CommRing R] [CharP R p] (x y : R), ((Nat.factorial p : ℕ) : ZMod p) = 0 ∧ (x + y) ^ p = x ^ p + y ^ p ∧ (x * y) ^ p = x ^ p * y ^ p ∧ (1 : R) ^ p = 1) ∧ (∀ (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A] (ε : A →ₐ[k] k) (a : A), ∃! p : k × A, p.2 ∈ RingHom.ker ε.toRingHom ∧ a = algebraMap k A p.1 + p.2) ∧ (∀ (p : ℕ) [Fact (Nat.Prime p)] (A : Type u) [CommRing A] (I : Ideal A), (∀ x ∈ I, ∀ y ∈ I, x * y = 0) → ∀ x ∈ I, x ^ p = 0) ∧ (∀ (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A] (I : Ideal A), (∀ x ∈ I, ∀ y ∈ I, x * y = 0) → ∀ (d : A →ₗ[k] A), (∀ a : A, d a ∈ I) → ((d 1 = 0 ∧ ∀ a b : A, d (a * b) = a * d b + d a * b) ↔ ((1 + d 1 = 1) ∧ (∀ a b : A, (a + d a) * (b + d b) = a * b + d (a * b))))) ∧ (∀ (k : Type u) (A : Type v) [CommRing k] [AddCommGroup A] [Module k A] (d₁ d₂ d₃ : A →ₗ[k] A), commBracket d₁ d₁ = 0 ∧ commBracket d₁ d₂ = -commBracket d₂ d₁ ∧ commBracket d₁ (commBracket d₂ d₃) + commBracket d₂ (commBracket d₃ d₁) + commBracket d₃ (commBracket d₁ d₂) = 0) := by sorry

end OMA.S_mo_265470
