import Mathlib

/-!
# Blow-up criterion and Chern torsion identity for Hermitian curvature flow

Source: https://mathoverflow.net/q/392818 (question body and comment [0]).

The question quotes Streets-Tian's finite-time singularity theorem for the
Hermitian curvature flow: if a singularity occurs at `t = τ`, then
`limsup_{t → τ} max { |Ω|_{C⁰}, |∇T|_{C⁰}, |T|_{C⁰} } = ∞`, so at least one of
`Ω`, `∇T`, or `T` blows up. Comment [0] notes the geometric meaning: for
holomorphic tangent fields, `h(T(x, y), z̄) = (∂h)(x, y, z̄)` (antisymmetrized
in `x, y`), so torsion blow-up means first derivatives of the metric blow up.

Conventions mapped to Mathlib:
- Blow-up of `f : ℝ → ℝ` along a filter `l : Filter ℝ` (e.g. `𝓝[<] τ`) is
  formulated as `∀ M : ℝ, ∃ᶠ t in l, M ≤ f t`.
- We prove: (1) if `max (f t) (max (g t) (h t))` is frequently `≥ M` for every
  `M : ℝ`, then at least one of `f`, `g`, or `h` is frequently `≥ M` for every
  `M : ℝ` (along any filter `l`),
  (2) the maximal existence-time bound `c / max (a, b, d^2)` with `c > 0` and
  `max (a, b, d^2) > 0` is strictly positive and scales inversely under
  rescaling `(a, b, d) ↦ (λ a, λ b, √λ d)` (for `λ > 0`), and
  (3) for any trilinear form `dh : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ`, the Chern
  torsion `T(x, y, z) = dh(x, y, z) - dh(y, x, z)` is alternating in `(x, y)`
  and vanishes identically iff `dh` is symmetric in its first two slots (the
  Kähler condition).

Not formalized: existence and uniqueness of solutions to the Hermitian
curvature flow PDE.

Credit: @yhay81
-/

namespace OMA.S_mo_392818

universe u

def blowsUp (l : Filter ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ᶠ t in l, M ≤ f t

theorem main : ∀ (l : Filter ℝ) (f g h : ℝ → ℝ), (blowsUp l (fun t ↦ max (f t) (max (g t) (h t))) ↔ blowsUp l f ∨ blowsUp l g ∨ blowsUp l h) ∧ (∀ c a b d lam : ℝ, 0 < c → 0 < lam → 0 < max a (max b (d ^ 2)) → 0 < c / max a (max b (d ^ 2)) ∧ c / max (lam * a) (max (lam * b) ((Real.sqrt lam * d) ^ 2)) = (1 / lam) * (c / max a (max b (d ^ 2)))) ∧ (∀ {V : Type u} [AddCommGroup V] [Module ℂ V] (dh : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ), let T : V → V → V → ℂ := fun x y z ↦ dh x y z - dh y x z; (∀ x y z : V, T x y z = -T y x z) ∧ (∀ x z : V, T x x z = 0) ∧ ((∀ x y z : V, T x y z = 0) ↔ ∀ x y z : V, dh x y z = dh y x z)) := by sorry

end OMA.S_mo_392818
