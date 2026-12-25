import Mathlib

/-!
# Gaseous `ℂ`-Modules: Null-Sequence Summability and Invertibility of `1 - r T` (MO 486881)

Source: https://mathoverflow.net/q/486881
Claims live in Question body:
- Question recalls the Clausen–Scholze notion of a gaseous `ℂ`-module: for some `0 < r < 1` and
  all sequences `(a_n)` converging to `0` in `A`, the sum `∑_i r^i a_i` exists in `A`, formulated
  as locality with respect to `1 - r T : M → M`, where `M := ℂ[ℕ_∞]/ℂ(∞)` is the universal null
  sequence and `T` is the shift.

Conventions mapped to Mathlib:
- Let `E : Type u` be any complex Banach space (`[NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E]`) and let `r : ℝ` satisfy `0 < r` and `r < 1`.
- Define the null-sequence space `IsNull a := Filter.Tendsto a Filter.atTop (nhds 0)` and the
  shifted operator `shiftOp r a n := a n - (r : ℂ) • a (n + 1)`.
- We prove:
  1. **Absolute summability**: for every null sequence `a : ℕ → E`, the series
     `fun i => (r : ℂ) ^ i • a i` is norm-summable (`Summable (fun i => ‖(r : ℂ) ^ i • a i‖)`)
     and summable (`Summable (fun i => (r : ℂ) ^ i • a i)`), with tail sums
     `fun k => (r : ℂ) ^ k • a (n + k)` summable for every `n : ℕ`.
  2. **Bijectivity of `1 - r T` on null sequences**: `shiftOp r` maps null sequences to null
     sequences, is injective on null sequences, and is surjective onto null sequences with explicit
     inverse `b ↦ fun n => ∑' k : ℕ, (r : ℂ) ^ k • b (n + k)`.
  3. **Necessity of `r < 1` (sharpness at `r = 1`)**: on `E = ℂ`, the harmonic sequence
     `a i := ((i + 1 : ℕ) : ℂ)⁻¹` converges to `0` (`IsNull a`), yet `fun i => (1 : ℂ) ^ i • a i`
     is NOT summable.

What is not stated: the site of light profinite sets, the condensed category `Mod_ℂ(Cond)`,
projectivity of `M = ℂ[ℕ_∞]/ℂ(∞)`, or derived locality `RHom(M, A) → RHom(M, A)` being an
equivalence.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_486881

/-- Predicate asserting that a sequence `a : ℕ → E` converges to `0`. -/
def IsNull {E : Type u} [NormedAddCommGroup E] (a : ℕ → E) : Prop :=
  Filter.Tendsto a Filter.atTop (nhds 0)

/-- The operator `(1 - r T)` acting on sequences `a : ℕ → E` by `(a n) - r • a (n + 1)`. -/
def shiftOp {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (a : ℕ → E) : ℕ → E :=
  fun n => a n - (r : ℂ) • a (n + 1)

/-- For every complex Banach space `E` and `0 < r < 1`, `r^i • a_i` is absolutely summable for
all null sequences, `1 - r T` is bijective on null sequences with explicit power-series inverse,
and at `r = 1` summability fails for `a_i = (i + 1)⁻¹` in `ℂ`. -/
theorem main : (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (r : ℝ), 0 < r → r < 1 → (∀ a : ℕ → E, IsNull a → Summable (fun i => ‖(r : ℂ) ^ i • a i‖) ∧ Summable (fun i => (r : ℂ) ^ i • a i)) ∧ (∀ a : ℕ → E, IsNull a → IsNull (shiftOp r a)) ∧ (∀ a₁ a₂ : ℕ → E, IsNull a₁ → IsNull a₂ → shiftOp r a₁ = shiftOp r a₂ → a₁ = a₂) ∧ (∀ b : ℕ → E, IsNull b → IsNull (fun n => ∑' k : ℕ, (r : ℂ) ^ k • b (n + k)) ∧ shiftOp r (fun n => ∑' k : ℕ, (r : ℂ) ^ k • b (n + k)) = b)) ∧ ∃ a : ℕ → ℂ, IsNull a ∧ ¬ Summable (fun i => (1 : ℂ) ^ i • a i) := by sorry

end OMA.S_mo_486881
