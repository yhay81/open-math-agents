import Mathlib

/-!
# Compact Exhaustion of Monotone Open Unions and Path-Connectedness (Open n-Manifolds)

Source: https://mathoverflow.net/q/434759 (question body and comments).

The question asks about classifying contractible open `n`-manifolds (`n ≥ 3`)
embedding in a compact `n`-manifold, recalling McMillan's theorem that every
irreducible contractible open 3-manifold is a monotone union of handlebodies
and Haken's finiteness bound on incompressible nonparallel surfaces.

We formalize the foundational topological exhaustion theorems for a monotone
open exhaustion `U : ℕ → Set X` (`∀ n, IsOpen (U n)`, `Monotone U`,
`⋃ n : ℕ, U n = Set.univ`):
1. Compact exhaustion containment: every compact subset `K : Set X` is
   contained in a single stage `U N` for some `N : ℕ` (so every continuous map
   from a compact space — in particular every path or loop `S¹ → X` — lands
   inside a single stage `U N`!).
2. Path-connectedness passes to monotone open unions: if every stage `U n`
   is path-connected (`∀ x ∈ U n, ∀ y ∈ U n, JoinedIn (U n) x y`), then `X`
   is path-connected (`∀ x y : X, Joined x y`).
3. Unbounded-complexity obstruction (exact logic of blowing up Haken's upper
   bound): if a sequence `f : ℕ → ℕ` satisfies `∀ B : ℕ, ∃ n : ℕ, B < f n`,
   then `f` admits no finite uniform upper bound across any embedding into a
   space obeying `∀ n, f n ≤ B`.

Not stated: McMillan's handlebody exhaustion theorem, Haken's finiteness
theorem for incompressible surfaces, and classification of contractible open
`n`-manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_434759

universe u

theorem main : (∀ (X : Type u) [TopologicalSpace X] (U : ℕ → Set X), (∀ n : ℕ, IsOpen (U n)) → Monotone U → (⋃ n : ℕ, U n) = Set.univ → (∀ K : Set X, IsCompact K → ∃ N : ℕ, K ⊆ U N) ∧ (∀ (C : Type u) [TopologicalSpace C] [CompactSpace C] (γ : C(C, X)), ∃ N : ℕ, ∀ c : C, γ c ∈ U N) ∧ ((∀ n : ℕ, ∀ x ∈ U n, ∀ y ∈ U n, JoinedIn (U n) x y) → ∀ x y : X, Joined x y)) ∧ (∀ f : ℕ → ℕ, (∀ B : ℕ, ∃ n : ℕ, B < f n) → ¬ ∃ B : ℕ, ∀ n : ℕ, f n ≤ B) := by sorry

end OMA.S_mo_434759
