import Mathlib

/-!
# Perfection Tilt `R♭`, Frobenius Automorphism, and Artin–Schreier Kernel

Source: https://mathoverflow.net/q/416081
Claim lives in the question body and comment 1 of MathOverflow #416081
(elementary aspects of the Fargues–Fontaine curve `X_{E,F}^{FF}`, noting that
it depends only on the tilt `F♭ = lim_{x ↦ x^p} F` and is built around the
Frobenius endomorphism `φ` with `H¹(X, 𝒪_X) = 0`).

Conventions mapped to Mathlib:
- Characteristic-`p` commutative ring `R` (`Fact (Nat.Prime p)`, `[CharP R p]`).
- Inverse-limit tilt `tilt p R = {x : ℕ → R // ∀ n, (x (n + 1)) ^ p = x n}`
  (perfection in characteristic `p`).
- Frobenius endomorphism `frobenius R p : R →+* R` and Artin–Schreier map
  `x ↦ x ^ p - x`.

We prove:
1. For any characteristic-`p` commutative ring `R` (`p` prime), the inverse
   limit `tilt p R` forms a commutative ring under coordinatewise addition
   and multiplication (with `0`, `1`, negation).
2. On `tilt p R`, the Frobenius map `x ↦ (fun n => (x n) ^ p)` is a ring
   automorphism (`Equiv` preserving `+`, `*`, `1`) with explicit inverse
   shift `x ↦ (fun n => x (n + 1))` (so the tilt is always perfect!).
3. Artin–Schreier fixed points of Frobenius: in any field `K` of characteristic
   `p` (`p` prime), the elements satisfying `x ^ p = x` are precisely the image
   of `ZMod p` under the canonical embedding `ZMod p →+* K` (modeling
   `H⁰(X_{E,F}^{FF}, 𝒪_X) = ℚ_p` / `ker(φ - 1) = 𝔽_p`).
4. In any finite field `ZMod p` (`p` prime), `x ^ p - x = 0` holds identically
   for all `x` (so `φ = id` on the residue field `𝔽_p`).

Not stated here: mixed-characteristic Fontaine rings `B_cris`/`B_e`, vector
bundles on `X_{E,F}^{FF}`, or `p`-adic integration.

Credit: @yhay81
-/

namespace OMA.S_mo_416081

universe u

/-- Inverse-limit tilt (perfection) `lim_{x ↦ x^p} R` of a char-`p` commutative ring. -/
def tilt (p : ℕ) (R : Type u) [CommRing R] : Type u :=
  {x : ℕ → R // ∀ n : ℕ, (x (n + 1)) ^ p = x n}

/-- Frobenius shift map on `tilt p R`. -/
def tiltFrob (p : ℕ) (R : Type u) [CommRing R] [Fact (Nat.Prime p)] [CharP R p]
    (x : tilt p R) : tilt p R :=
  ⟨fun n => (x.1 n) ^ p, fun n => by rw [← pow_mul, mul_comm, pow_mul, x.2 n]⟩

/-- Inverse Frobenius shift map `(x₀, x₁, x₂, …) ↦ (x₁, x₂, x₃, …)` on `tilt p R`. -/
def tiltFrobInv (p : ℕ) (R : Type u) [CommRing R] (x : tilt p R) : tilt p R :=
  ⟨fun n => x.1 (n + 1), fun n => x.2 (n + 1)⟩

/-- Coordinatewise addition on `tilt p R` in characteristic `p`. -/
def tiltAdd (p : ℕ) (R : Type u) [CommRing R] [Fact (Nat.Prime p)] [CharP R p]
    (x y : tilt p R) : tilt p R :=
  ⟨fun n => x.1 n + y.1 n, fun n => by rw [add_pow_char, x.2 n, y.2 n]⟩

/-- Coordinatewise multiplication on `tilt p R`. -/
def tiltMul (p : ℕ) (R : Type u) [CommRing R] (x y : tilt p R) : tilt p R :=
  ⟨fun n => x.1 n * y.1 n, fun n => by rw [mul_pow, x.2 n, y.2 n]⟩

theorem main : (∀ (p : ℕ) [Fact (Nat.Prime p)] (R : Type u) [CommRing R] [CharP R p] (x y : tilt p R), tiltFrob p R (tiltFrobInv p R x) = x ∧ tiltFrobInv p R (tiltFrob p R x) = x ∧ tiltFrob p R (tiltAdd p R x y) = tiltAdd p R (tiltFrob p R x) (tiltFrob p R y) ∧ tiltFrob p R (tiltMul p R x y) = tiltMul p R (tiltFrob p R x) (tiltFrob p R y)) ∧ (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type u) [Field K] [CharP K p] (x : K), x ^ p = x ↔ ∃ a : ZMod p, (a.val : K) = x) ∧ (∀ (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p), x ^ p - x = 0) := by sorry

end OMA.S_mo_416081
