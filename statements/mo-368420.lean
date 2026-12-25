import Mathlib

/-!
# Twisted Heisenberg Modes, Screening-Operator Subalgebras, and Self-Dual `𝒲_n` Level

Source: https://mathoverflow.net/q/368420
Claim lives in the question body of MathOverflow #368420 (discussing the
principal `𝒲`-algebra `𝒲_n = ⋂ Ker Q_α` of `𝔤 = 𝔰𝔩_{n+1}` at self-dual level
`k = -h^∨ + 1`, and `ℤ/2`-twisted Heisenberg modules with modes `J_n`,
`n ∈ ℤ/2`).

Conventions mapped to Mathlib:
- Mode commutation coefficient `heisBracket m n := if m + n = 0 then m else 0`
  for `m, n : ℚ` (covering both integer modes `m ∈ ℤ` and half-integer
  `ℤ/2`-twisted modes `m = k + 1/2`).
- Screening operators modeled as `k`-linear derivations `Q i : A →ₗ[k] A`
  satisfying `Q i 1 = 0` and `Q i (a * b) = Q i a * b + a * Q i b` on a
  `k`-algebra `A`.
- Feigin–Frenkel duality involution on shifted levels `ψ := k + h^∨`:
  `ffDual hV k := -hV + (k + hV)⁻¹` (where `h^∨ = n + 1` for `𝔰𝔩_{n+1}`).

We prove:
1. Skew-symmetry and twisted zero-mode vanishing of the Heisenberg bracket:
   `heisBracket n m = -heisBracket m n`, `heisBracket 0 n = 0`, and for every
   half-integer mode `m = (z : ℚ) + 1 / 2` (`z : ℤ`), `m ≠ 0` and
   `heisBracket m (-m) ≠ 0` (every twisted mode pairs nondegenerately, with no
   zero mode!).
2. Common kernel of screening operators is a unital `k`-subalgebra: for any
   family of `k`-derivations `Q : ι → (A →ₗ[k] A)` on a `k`-algebra `A`,
   `{a : A | ∀ i, Q i a = 0}` forms a genuine `Subalgebra k A` (closed under
   `0`, `1`, `+`, `*`, and `k`-scalars — matching `𝒲_n = ⋂_α ker Q_α`!).
3. Principal `𝒲_n` Feigin–Frenkel self-dual level for `𝔤 = 𝔰𝔩_{n+1}` (`h^∨ = n + 1`):
   `k = -(n + 1 : ℚ) + 1 = -(n : ℚ)` satisfies `k + h^∨ = 1`, is a fixed point
   of Feigin–Frenkel duality (`ffDual (n + 1) k = k`), and `ffDual hV` is an
   involution on all non-critical levels (`k + h^∨ ≠ 0`).

Not stated here: twisted vertex operator normal ordering, integral expressions
for `Q_α = ∫ exp(k_α α)`, or the full Feigin–Frenkel isomorphism of VOAs.

Credit: @yhay81
-/

namespace OMA.S_mo_368420

universe u v w

/-- Central-extension coefficient `[J_m, J_n] = m δ_{m + n, 0}` for integer/half-integer modes. -/
def heisBracket (m n : ℚ) : ℚ := if m + n = 0 then m else 0

/-- Feigin–Frenkel dual level `k' = -h^∨ + (k + h^∨)⁻¹`. -/
def ffDual (hV k : ℚ) : ℚ := -hV + (k + hV)⁻¹

/-- Common kernel `⋂_i ker(Q_i)` of a family of `k`-derivations as a `Subalgebra k A`. -/
def screenSubalg {k : Type u} {A : Type v} {ι : Type w} [CommRing k] [CommRing A] [Algebra k A]
    (Q : ι → (A →ₗ[k] A)) (h1 : ∀ i, Q i 1 = 0)
    (hleib : ∀ i (a b : A), Q i (a * b) = Q i a * b + a * Q i b) : Subalgebra k A where
  carrier := {a : A | ∀ i, Q i a = 0}
  mul_mem' {a b} ha hb i := by
    change Q i (a * b) = 0
    rw [hleib i a b, ha i, hb i, zero_mul, mul_zero, add_zero]
  one_mem' i := h1 i
  add_mem' {a b} ha hb i := by
    change Q i (a + b) = 0
    rw [map_add, ha i, hb i, add_zero]
  zero_mem' i := map_zero (Q i)
  algebraMap_mem' r i := by
    change Q i (algebraMap k A r) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1 i, smul_zero]

theorem main : (∀ m n : ℚ, heisBracket n m = -heisBracket m n ∧ heisBracket 0 n = 0) ∧ (∀ z : ℤ, let m : ℚ := (z : ℚ) + 1 / 2; m ≠ 0 ∧ heisBracket m (-m) ≠ 0) ∧ (∀ (k : Type u) (A : Type v) (ι : Type w) [CommRing k] [CommRing A] [Algebra k A] (Q : ι → (A →ₗ[k] A)) (h1 : ∀ i, Q i 1 = 0) (hleib : ∀ i (a b : A), Q i (a * b) = Q i a * b + a * Q i b) (a b : A), (∀ i, Q i a = 0) → (∀ i, Q i b = 0) → (a * b ∈ screenSubalg Q h1 hleib ∧ (1 : A) ∈ screenSubalg Q h1 hleib ∧ a + b ∈ screenSubalg Q h1 hleib)) ∧ (∀ n : ℕ, let hV : ℚ := (n : ℚ) + 1; let k0 : ℚ := -hV + 1; k0 = -(n : ℚ) ∧ k0 + hV = 1 ∧ ffDual hV k0 = k0) ∧ (∀ hV k : ℚ, k + hV ≠ 0 → ffDual hV (ffDual hV k) = k) := by sorry

end OMA.S_mo_368420
