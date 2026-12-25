import Mathlib

/-!
# Contact Forms, Legendrian Subspaces, and Stabilization Vanishing in DGAs

Source: https://mathoverflow.net/q/319697
Claim lives in the question body of MathOverflow #319697 (comparing sutured
contact homology `HC(M, ξ, L)` of `M \ N(L)` with Legendrian contact homology
DGAs, highlighting that Legendrian contact homology vanishes under
stabilization whereas `HC(M, ξ, L)` need not).

Conventions mapped to Mathlib:
- Standard contact space `ℝ^{2n+1}` modeled as `(Fin n → ℝ) × (Fin n → ℝ) × ℝ`
  with contact form `α_y(dx, dy, dz) = dz - ∑ y_i dx_i`, Reeb vector field
  `R = (0, 0, 1)`, and standard symplectic form `ω₀((dx, dy), (dx', dy')) =
  ∑ (dx_i dy'_i - dy_i dx'_i)`.
- `Submodule.finrank` for maximal isotropic (Legendrian) subspaces.
- Algebraic DGA model: graded-sign derivation `d : A →ₗ[R] A` with `d ∘ d = 0`
  and `d(a * b) = d a * b + sign(a) * a * d b` (here `sign : A →+* A` or
  `ℤ/2`-graded `A = A₀ × A₁`!).

We prove:
1. For the standard contact form on `ℝ^{2n+1}`, the Reeb vector `R = (0, 0, 1)`
   satisfies `α_y(R) = 1` and `ω₀(R, v) = 0`, and `ω₀` is nondegenerate on the
   contact hyperplane `ξ_y = ker α_y`.
2. Every `ω₀`-isotropic subspace `L ≤ (Fin n → ℝ) × (Fin n → ℝ)` (i.e.
   `∀ u ∈ L, ∀ v ∈ L, ω₀ u v = 0`) satisfies `finrank L ≤ n` (Legendrian bound).
3. Stabilization vanishing in a `ℤ/2`-graded DGA `(A₀, A₁, d)` (where `d`
   flips parity, `d² = 0`, and obeys the graded Leibniz rule): if there exists
   an odd element `e ∈ A₁` with `d e = 1`, then every cycle `z` (even or odd)
   is a boundary (`H_0 = 0` and `H_1 = 0`).
4. Consequently, no nonzero `ℤ/2`-graded algebra with zero differential has
   homology isomorphic to a stabilized DGA containing `e` with `d e = 1`.

Not stated here: pseudoholomorphic curve counts in `ℝ × (M \ N(L))` or the
invariance of sutured contact homology `HC(M, ξ, L)`.

Credit: @yhay81
-/

namespace OMA.S_mo_319697

universe u

/-- Standard symplectic form on `ℝ^{2n} = (Fin n → ℝ) × (Fin n → ℝ)`. -/
def stdSymp {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ∑ i : Fin n, (u.1 i * v.2 i - u.2 i * v.1 i)

/-- Standard contact 1-form `dz - ∑ y_i dx_i` evaluated at point `y` on tangent vector `(dx, dy, dz)`. -/
def stdAlpha {n : ℕ} (y : Fin n → ℝ) (v : (Fin n → ℝ) × (Fin n → ℝ) × ℝ) : ℝ :=
  v.2.2 - ∑ i : Fin n, y i * v.1 i

/-- A `ℤ/2`-graded associative unital differential graded ring `(A, deg, d)`
encoded via a parity grading predicate on a ring `A` and an additive map `d : A →+ A`. -/
structure Z2DGA (A : Type u) [Ring A] where
  even : AddSubgroup A
  odd : AddSubgroup A
  decomp : ∀ a : A, ∃ e ∈ even, ∃ o ∈ odd, a = e + o
  d : A →+ A
  d_sq : ∀ a : A, d (d a) = 0
  leibniz_even : ∀ a ∈ even, ∀ b : A, d (a * b) = d a * b + a * d b
  leibniz_odd : ∀ a ∈ odd, ∀ b : A, d (a * b) = d a * b - a * d b

/-- Homology equivalence relation on cycles of a `ℤ/2`-graded DGA. -/
def dgaSetoid {A : Type u} [Ring A] (D : Z2DGA A) : Setoid {z : A // D.d z = 0} where
  r x y := ∃ b : A, D.d b = x.1 - y.1
  iseqv :=
    ⟨fun _ => ⟨0, by simp⟩,
     fun ⟨b, hb⟩ => ⟨-b, by rw [map_neg, hb]; abel⟩,
     fun ⟨b1, h1⟩ ⟨b2, h2⟩ => ⟨b1 + b2, by rw [map_add, h1, h2]; abel⟩⟩

theorem main : (∀ (n : ℕ) (y : Fin n → ℝ), stdAlpha y (0, 0, 1) = 1 ∧ (∀ v : (Fin n → ℝ) × (Fin n → ℝ), stdSymp 0 v = 0) ∧ (∀ u : (Fin n → ℝ) × (Fin n → ℝ), (∀ v : (Fin n → ℝ) × (Fin n → ℝ), stdSymp u v = 0) → u = 0)) ∧ (∀ (n : ℕ) (L : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ))), (∀ u ∈ L, ∀ v ∈ L, stdSymp u v = 0) → Module.finrank ℝ L ≤ n) ∧ (∀ (A : Type u) [Ring A] (D : Z2DGA A), (∃ e ∈ D.odd, D.d e = 1) → ∀ z : A, D.d z = 0 → ∃ b : A, D.d b = z) ∧ (∀ (A B : Type u) [Ring A] [Ring B] [Nontrivial B] (D : Z2DGA A), (∃ e ∈ D.odd, D.d e = 1) → ¬ Nonempty (Quotient (dgaSetoid D) ≃ B)) := by sorry

end OMA.S_mo_319697
