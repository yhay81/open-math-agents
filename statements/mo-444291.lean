import Mathlib

/-!
# Goodwillie-Entire Functors: Closure Under Arbitrary Limits of Excisive Functors and Finite Limits

Source: https://mathoverflow.net/q/444291 (question body).

The question defines a functor `F : Spaces → Spaces` to be *entire* if for
every `X`, there exists `ρ ∈ ℤ` (or `ℕ`) such that `F` is `ρ`-analytic at `X`,
notes that `n`-excisive functors are `(-2)`-analytic everywhere (hence entire),
and claims that limits of `n`-excisive functors (even when `n` varies over the
limit diagram) are likewise entire.

We formalize the exact order-theoretic closure and separation theorems for any
monotonic `ρ`-analyticity predicate `Analytic : ℤ → X → Prop`
(`ρ₁ ≤ ρ₂ → Analytic ρ₁ x → Analytic ρ₂ x`):
1. Uniformly bounded limits (in particular, arbitrary limits of `n`-excisive
   functors, all `(-2)`-analytic regardless of `n`!): for any index type `ι`
   and family `P : ι → ℤ → X → Prop`, if `∀ i x, P i (-2) x`, then
   `∀ x, ∃ ρ : ℤ, ∀ i, P i ρ x` (with `ρ = -2`).
2. Finite limits of arbitrary entire functors: if `P i` is upward-closed in `ρ`
   and entire for every `i` in a finite set `s : Finset ι`, then the finite
   limit predicate `fun ρ x => ∀ i ∈ s, P i ρ x` is entire (taking `ρ` to be
   the finite supremum of the individual analyticity radii!).
3. Strict failure of uniform analyticity for unbounded varying radii:
   for the concrete family `Q n ρ := (n : ℤ) ≤ ρ` (`n : ℕ`), each `Q n` is
   upward-closed and entire (`∃ ρ, Q n ρ`), yet no single finite `ρ : ℤ`
   satisfies `∀ n : ℕ, Q n ρ`.

Not stated: Goodwillie Taylor towers in `∞`-categories of spaces, `n`-excisive
approximations `P_n F`, and classification of entire functors as limits of
excisive functors.

Credit: @yhay81
-/

namespace OMA.S_mo_444291

universe u v

theorem main : (∀ (ι : Type u) (X : Type v) (P : ι → ℤ → X → Prop), (∀ (i : ι) (x : X), P i (-2) x) → ∀ x : X, ∃ ρ : ℤ, ∀ i : ι, P i ρ x) ∧ (∀ (ι : Type u) (X : Type v) (s : Finset ι) (P : ι → ℤ → X → Prop), (∀ (i : ι) (ρ₁ ρ₂ : ℤ) (x : X), ρ₁ ≤ ρ₂ → P i ρ₁ x → P i ρ₂ x) → (∀ i ∈ s, ∀ x : X, ∃ ρ : ℤ, P i ρ x) → ∀ x : X, ∃ ρ : ℤ, ∀ i ∈ s, P i ρ x) ∧ ((∀ n : ℕ, ∃ ρ : ℤ, (n : ℤ) ≤ ρ) ∧ ¬ ∃ ρ : ℤ, ∀ n : ℕ, (n : ℤ) ≤ ρ) := by sorry

end OMA.S_mo_444291
