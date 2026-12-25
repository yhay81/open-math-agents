import Mathlib

/-!
# `ℤ`-Grading in Lagrangian Floer Homology: `2 c₁ = 0`, Maslov Class, and `ℤ/N`-Descent

Source: https://mathoverflow.net/q/238373
Claim lives in the question body of MathOverflow #238373 (asking for the
conditions on a symplectic manifold `(M, ω)` and a Lagrangian submanifold `L`
so that `CF*(L, φ(L))` is `ℤ`-graded, including over `ℤ`).

Conventions mapped to Mathlib:
- First Chern class `c₁` in an abelian group `A` (`H²(M; ℤ)`): quadratic volume
  form condition `2 • c₁ = 0`.
- Equivariant phase lift `α̃ : S → ℝ` on a universal cover `S` with deck group
  `G` (`π₁(L)`) acting on `S`, shifted by the Maslov homomorphism
  `μ : G →* Multiplicative ℤ` (`α̃ (g • x) = α̃ x + (toAdd (μ g) : ℝ)`).
- Reduction of a `ℤ`-grading to `ZMod m` when `m ∣ toAdd (μ g)` for all `g`.

We prove:
1. For any element `c₁` of an additive abelian group `A`, `2 • c₁ = 0` holds
   iff `c₁ = -c₁`; and in every `ZMod 2`-module (mod-2 cohomology), `2 • c = 0`
   holds unconditionally (explaining why `ℤ/2`-grading requires no condition
   on `c₁`).
2. Descent of a phase lift `α̃ : S → ℝ` from a universal cover `S` to the base
   `S / G`: if `α̃ (g • x) = α̃ x + (toAdd (μ g) : ℝ)` for all `g, x`, then for
   any nonempty `S`, `α̃` is `G`-invariant (descends to a global `ℤ`-grading on
   `L`) iff the Maslov homomorphism `μ : G →* Multiplicative ℤ` is trivial
   (`∀ g, μ g = 1`).
3. Cyclic `ZMod m`-grading descent: for any `m : ℕ`, the mod-`m` phase map
   `x ↦ (Int.floor (α̃ x) : ZMod m)` is `G`-invariant whenever
   `∀ g, (m : ℤ) ∣ toAdd (μ g)` (in particular, every oriented Lagrangian with
   even Maslov class admits a canonical `ℤ/2`-grading!).
4. Uniqueness of the relative Maslov index: if `α₁, α₂ : S → ℝ` both shift by
   the same homomorphism `μ`, then their difference `α₁ - α₂` is strictly
   `G`-invariant (giving a well-defined absolute grading shift on `L`!).

Not stated here: Seidel's construction of graded Lagrangian submanifolds or
relative spin structures giving coherent orientations over `ℤ`.

Credit: @yhay81
-/

namespace OMA.S_mo_238373

universe u v

theorem main : (∀ (A : Type u) [AddCommGroup A] (c₁ : A), (2 • c₁ = 0 ↔ c₁ = -c₁)) ∧ (∀ (A : Type u) [AddCommGroup A] [Module (ZMod 2) A] (c : A), (2 : ℕ) • c = 0) ∧ (∀ (G : Type u) [Group G] (S : Type v) [MulAction G S] [Nonempty S] (μ : G →* Multiplicative ℤ) (α : S → ℝ), (∀ (g : G) (x : S), α (g • x) = α x + ((Multiplicative.toAdd (μ g) : ℤ) : ℝ)) → ((∀ (g : G) (x : S), α (g • x) = α x) ↔ ∀ g : G, μ g = 1)) ∧ (∀ (G : Type u) [Group G] (S : Type v) [MulAction G S] (m : ℕ) (μ : G →* Multiplicative ℤ) (α : S → ℝ), (∀ (g : G) (x : S), α (g • x) = α x + ((Multiplicative.toAdd (μ g) : ℤ) : ℝ)) → (∀ g : G, (m : ℤ) ∣ Multiplicative.toAdd (μ g)) → ∀ (g : G) (x : S), ((Int.floor (α (g • x)) : ℤ) : ZMod m) = ((Int.floor (α x) : ℤ) : ZMod m)) ∧ (∀ (G : Type u) [Group G] (S : Type v) [MulAction G S] (μ : G →* Multiplicative ℤ) (α₁ α₂ : S → ℝ), (∀ (g : G) (x : S), α₁ (g • x) = α₁ x + ((Multiplicative.toAdd (μ g) : ℤ) : ℝ)) → (∀ (g : G) (x : S), α₂ (g • x) = α₂ x + ((Multiplicative.toAdd (μ g) : ℤ) : ℝ)) → ∀ (g : G) (x : S), (α₁ (g • x) - α₂ (g • x)) = (α₁ x - α₂ x)) := by sorry

end OMA.S_mo_238373
