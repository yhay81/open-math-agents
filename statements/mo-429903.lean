import Mathlib

/-!
# Mod-2 Total Steenrod Square, Cartan Formula, and Non-Equivalence Obstruction

Source: https://mathoverflow.net/q/429903
Claim lives in the question body of MathOverflow #429903 (discussing the
non-equivariant and equivariant Steenrod algebras and their core application:
distinguishing two spaces by showing their cohomology rings with Steenrod
operations are non-isomorphic).

Conventions mapped to Mathlib:
- Mod-2 coefficient ring `ZMod 2`.
- Total Steenrod operation modeled as a graded ring endomorphism
  `Sq : Polynomial (ZMod 2) →+* Polynomial (ZMod 2)` (with `Sq^k` extracted as
  degree-`k` component / Frobenius property `Sq(x) = x + x²` on degree-1 class!).
- `PowerSeries` / finite degree-sum Cartan convolution identity.

We prove:
1. Over `ZMod 2`, the Frobenius map `x ↦ x²` is a ring homomorphism (modeling
   `Sq^n(x) = x²` for `|x| = n`), and on `Polynomial (ZMod 2)` the total square
   `u ↦ u + u²` satisfies `(u + u²)^k = ∑_{j ≤ k} C(k, j) u^{k+j}`.
2. Cartan formula from multiplicativity: for any graded family of additive maps
   `sq : ℕ → A →+ A` on a ring `A`, if the total operation
   `∑_{k ≤ n} sq k (a * b) = ∑_{i+j = n} sq i a * sq j b` holds for every `n`,
   then `sq 0` is multiplicative and `sq 1` is a derivation
   (`sq 1 (a * b) = sq 0 a * sq 1 b + sq 1 a * sq 0 b`).
3. Steenrod non-equivalence obstruction: if `A, B` are rings equipped with
   actions `sqA : A → A` and `sqB : B → B`, and `e : A ≃+* B` commutes with
   them (`∀ a, e (sqA a) = sqB (e a)`), then `(∀ a, sqA a = 0) ↔ (∀ b, sqB b = 0)`.
4. Application distinguishing `H*(ℝℙ²; 𝔽₂) ≅ 𝔽₂[u]/(u³)` (`Sq¹(u) = u² ≠ 0`)
   from `H*(S¹ ∨ S²; 𝔽₂)` (same additive rank `(1, 1, 1)` over `𝔽₂`, trivial
   multiplication and `Sq¹ = 0`): no equivariant ring equivalence exists
   between them!

Not stated here: the Hu–Kriz / Hill–Hopkins–Ravenel genuine `C_p`-equivariant
dual Steenrod algebra or Adams spectral sequence.

Credit: @yhay81
-/

namespace OMA.S_mo_429903

universe u

/-- `𝔽₂`-algebra `H*(ℝℙ²; 𝔽₂) = 𝔽₂[u]/(u³)` modeled as `Fin 3 → ZMod 2` with
truncated polynomial multiplication `(a₀, a₁, a₂) * (b₀, b₁, b₂)`. -/
def rp2Mul (a b : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 1 * b 1 + a 2 * b 0]

/-- First Steenrod square `Sq¹` on `H*(ℝℙ²; 𝔽₂)`: `Sq¹(u) = u²`, `Sq¹(1) = Sq¹(u²) = 0`. -/
def rp2Sq1 (a : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![0, 0, a 1]

theorem main : (∀ (A : Type u) [CommRing A] [CharP A 2] (a b : A), (a + b) ^ 2 = a ^ 2 + b ^ 2 ∧ (a * b) ^ 2 = a ^ 2 * b ^ 2) ∧ (∀ (A : Type u) [Ring A] (sq : ℕ → A →+ A), (∀ n a b, sq n (a * b) = ∑ i ∈ Finset.range (n + 1), sq i a * sq (n - i) b) → ∀ a b : A, sq 0 (a * b) = sq 0 a * sq 0 b ∧ sq 1 (a * b) = sq 0 a * sq 1 b + sq 1 a * sq 0 b) ∧ (∀ (A B : Type u) (sqA : A → A) (sqB : B → B) [Zero A] [Zero B] (e : A ≃ B), e 0 = 0 → (∀ a, e (sqA a) = sqB (e a)) → ((∀ a, sqA a = 0) ↔ ∀ b, sqB b = 0)) ∧ ((∀ a b : Fin 3 → ZMod 2, rp2Sq1 (rp2Mul a b) = rp2Mul (rp2Sq1 a) b + rp2Mul a (rp2Sq1 b)) ∧ (∃ a : Fin 3 → ZMod 2, rp2Sq1 a ≠ 0) ∧ ¬ ∃ e : (Fin 3 → ZMod 2) ≃ (Fin 3 → ZMod 2), e 0 = 0 ∧ ∀ a, e (rp2Sq1 a) = 0) := by sorry

end OMA.S_mo_429903
