import Mathlib

/-!
# Vector-Bundle Connection Curvature Tensoriality and Geodesic Energy Conservation

Source: https://mathoverflow.net/q/420221 (question body and comments).

The question asks for treatments of Riemannian geometry from a vector/principal
bundle viewpoint, covering connections, curvature, holonomy, and geodesic
sprays (the comment points to Michor's *Topics in Differential Geometry*).

We formalize two foundational theorems of connection and geodesic theory:
1. Tensoriality and skew-symmetry of curvature: given a commutative `ℝ`-algebra
   `A` (modeling `C^∞(M)`), an `A`-module `E` (modeling sections `Γ(E)`),
   `ℝ`-derivations `X, Y : Derivation ℝ A A`, and covariant derivative operators
   `∇X, ∇Y, ∇XY : E →ₗ[ℝ] E` satisfying the Leibniz rules
   `∇X (f • s) = (X f) • s + f • ∇X s`,
   `∇Y (f • s) = (Y f) • s + f • ∇Y s`, and
   `∇XY (f • s) = (X (Y f) - Y (X f)) • s + f • ∇XY s`,
   the curvature operator `curvOp ∇X ∇Y ∇XY s = ∇X (∇Y s) - ∇Y (∇X s) - ∇XY s`
   is strictly `A`-linear (`curvOp ∇X ∇Y ∇XY (f • s) = f • curvOp ∇X ∇Y ∇XY s`),
   and obeys skew-symmetry `curvOp ∇Y ∇X (-∇XY) s = -curvOp ∇X ∇Y ∇XY s`.
2. Geodesic kinetic-energy conservation: for any curve with velocity
   `v : ℝ → Fin n → ℝ` and acceleration `a : ℝ → Fin n → ℝ` obeying
   `HasDerivAt (fun s => v s i) (a t i) t` and the orthogonality / geodesic
   condition `∑ i : Fin n, v t i * a t i = 0`, the kinetic energy
   `E t = (∑ i : Fin n, v t i ^ 2) / 2` has zero derivative everywhere and is
   constant (`∀ s t : ℝ, E s = E t`).

Not stated: principal bundles, Ambrose-Singer holonomy theorem, and geodesic
sprays on tangent bundles of smooth manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_420221

universe u

/-- Curvature operator `R(X, Y) s = ∇_X(∇_Y s) - ∇_Y(∇_X s) - ∇_{[X,Y]} s`. -/
def curvOp {E : Type u} [AddCommGroup E] [Module ℝ E]
    (covX covY covXY : E →ₗ[ℝ] E) (s : E) : E :=
  covX (covY s) - covY (covX s) - covXY s

theorem main : (∀ (A E : Type u) [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module ℝ E] [Module A E] (X Y : Derivation ℝ A A) (covX covY covXY : E →ₗ[ℝ] E), (∀ (f : A) (s : E), covX (f • s) = (X f) • s + f • covX s) → (∀ (f : A) (s : E), covY (f • s) = (Y f) • s + f • covY s) → (∀ (f : A) (s : E), covXY (f • s) = (X (Y f) - Y (X f)) • s + f • covXY s) → ∀ (f : A) (s : E), curvOp covX covY covXY (f • s) = f • curvOp covX covY covXY s ∧ curvOp covY covX (-covXY) s = -curvOp covX covY covXY s) ∧ (∀ (n : ℕ) (v a : ℝ → Fin n → ℝ), (∀ (i : Fin n) (t : ℝ), HasDerivAt (fun s => v s i) (a t i) t) → (∀ t : ℝ, (∑ i : Fin n, v t i * a t i) = 0) → (∀ t : ℝ, HasDerivAt (fun s => (∑ i : Fin n, v s i ^ 2) / 2) 0 t) ∧ (∀ s t : ℝ, (∑ i : Fin n, v s i ^ 2) / 2 = (∑ i : Fin n, v t i ^ 2) / 2)) := by sorry

end OMA.S_mo_420221
