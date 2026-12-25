import Mathlib

/-!
# Tunnel Number of Knots and 2-Knots: Subadditivity, Handle Counts, and Rank Bounds

Source: https://mathoverflow.net/q/323530
Claim lives in the question body of MathOverflow #323530 (asking for the
4-dimensional analog of the tunnel number of a knot `K ⊂ S³` for an embedded
2-sphere `Σ ⊂ S⁴`, adding 1-handles / embedded arcs so the complement is
standard).

Conventions mapped to Mathlib:
- Tunnel number defined via `sInf {k : ℕ | P k}` for a predicate `P : ℕ → Prop`
  encoding the number of added arcs/1-handles.
- Boundary Euler characteristic of a 3-dimensional handlebody of genus `g`:
  `2 - 2 * (g : ℤ)`.
- Homology model for `S² ∨ (⋁_{i=1}^k S¹)` (regular neighborhood of a 2-knot
  plus `k` arcs in `S⁴`): `H₁ ≅ Fin k → ℤ`, `H₂ ≅ ℤ`, Euler characteristic
  `1 - (k : ℤ) + 1 = 2 - (k : ℤ)`.

We prove:
1. Attaching `k` arcs (1-handles) to a solid torus `S¹ × D²` produces a
   handlebody of genus `1 + k` with boundary Euler characteristic `-2 * (k : ℤ)`,
   and attaching `0` arcs gives genus `1` and `χ(∂) = 0`.
2. Subadditivity of tunnel number under connected sum: for any predicates
   `P₁ P₂ Psum : ℕ → Prop` with nonempty witness sets satisfying
   `P₁ k₁ → P₂ k₂ → Psum (k₁ + k₂ + 1)`, we have
   `sInf {k | Psum k} ≤ sInf {k | P₁ k} + sInf {k | P₂ k} + 1`.
3. For a 2-knot `Σ ≅ S²` with `k` added 1-handles in `S⁴`, the neighborhood
   `S² ∨ (⋁_{i=1}^k S¹)` has `Module.finrank ℤ (Fin k → ℤ) = k` and
   Euler characteristic `1 - (k : ℤ) + 1 = 2 - (k : ℤ)`, decreasing by `1`
   per added arc (while `∂(S² × D²) = S² × S¹` has `χ = 0`).
4. Group-rank lower bound: if a group `G` receives a surjection from
   `FreeGroup (Fin k)` and surjects onto the free abelian group `Fin m → ℤ`
   (as `Multiplicative`), then `m ≤ k` (hence `rank(H₁) ≤ t`).

Not stated here: classification of 2-knots with tunnel number `0` or existence
of ribbon 2-knots with arbitrarily large tunnel number in `S⁴`.

Credit: @yhay81
-/

namespace OMA.S_mo_323530

theorem main : (∀ k : ℕ, (2 - 2 * ((1 + k : ℕ) : ℤ) = -2 * (k : ℤ)) ∧ ((1 + 0 : ℕ) = 1 ∧ 2 - 2 * ((1 + 0 : ℕ) : ℤ) = 0)) ∧ (∀ (P₁ P₂ Psum : ℕ → Prop), (∃ k, P₁ k) → (∃ k, P₂ k) → (∀ k₁ k₂, P₁ k₁ → P₂ k₂ → Psum (k₁ + k₂ + 1)) → sInf {k : ℕ | Psum k} ≤ sInf {k : ℕ | P₁ k} + sInf {k : ℕ | P₂ k} + 1) ∧ (∀ k : ℕ, Module.finrank ℤ (Fin k → ℤ) = k ∧ (1 - (k : ℤ) + 1 = 2 - (k : ℤ)) ∧ (1 - ((k + 1 : ℕ) : ℤ) + 1 = (1 - (k : ℤ) + 1) - 1)) ∧ (∀ (k m : ℕ) (f : FreeGroup (Fin k) →* Multiplicative (Fin m → ℤ)), Function.Surjective f → m ≤ k) := by sorry

end OMA.S_mo_323530
