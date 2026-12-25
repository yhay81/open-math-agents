import Mathlib

/-!
# Free Loop Space S^1-Action, Evaluation Section, and BV Bracket Identities

Source: https://mathoverflow.net/q/420211 (question body and comments).

The question asks which string-topology operations (such as the loop product
and Batalin-Vilkovisky structure) on the free loop space `Map(S¹, M)` persist
for compact oriented manifolds with boundary.

We formalize the foundational geometry of the free loop space
`FreeLoop X = C(AddCircle (1 : ℝ), X)` and the algebraic Batalin-Vilkovisky
bracket induced by an `S¹`-operator `Δ` with `Δ ∘ Δ = 0`:
1. Circle rotation action `loopRot θ γ t = γ (t + θ)` on `FreeLoop X`:
   satisfies `loopRot 0 γ = γ`, `loopRot (θ₁ + θ₂) γ = loopRot θ₁ (loopRot θ₂ γ)`,
   and fixes every constant loop `constLoop x`.
2. Evaluation map `loopEv γ = γ 0` and constant-loop section
   `constLoop x = fun _ => x`: `loopEv` is continuous and surjective,
   `loopEv (constLoop x) = x`, and `loopEv` identifies the basepoint fiber
   `{ γ : FreeLoop X | γ 0 = x }` with pointed loops.
3. Batalin-Vilkovisky bracket `bvBracket Δ a b = Δ (a * b) - Δ a * b - a * Δ b`
   for a commutative `R`-algebra `A` and `R`-linear operator `Δ : A →ₗ[R] A`
   satisfying `Δ (Δ a) = 0`:
   - symmetry: `bvBracket Δ a b = bvBracket Δ b a`,
   - reconstruction of product deviation:
     `Δ (a * b) = bvBracket Δ a b + Δ a * b + a * Δ b`,
   - unit vanishing: if `Δ 1 = 0`, then `bvBracket Δ 1 b = 0` and
     `bvBracket Δ a 1 = 0`,
   - `Δ`-compatibility: `Δ (bvBracket Δ a b) = -Δ (Δ a * b) - Δ (a * Δ b)`.

Not stated: homology of `Map(S¹, M)`, Chas-Sullivan intersection product, and
string-topology operations for manifolds with boundary.

Credit: @yhay81
-/

namespace OMA.S_mo_420211

universe u

/-- Free loop space `Map(S¹, X)` modeled as continuous maps from `AddCircle (1 : ℝ)`. -/
abbrev FreeLoop (X : Type u) [TopologicalSpace X] : Type u :=
  C(AddCircle (1 : ℝ), X)

/-- `S¹`-rotation of a free loop by `θ`. -/
def loopRot {X : Type u} [TopologicalSpace X] (θ : AddCircle (1 : ℝ))
    (γ : FreeLoop X) : FreeLoop X :=
  γ.comp ⟨fun t => t + θ, continuous_id.add continuous_const⟩

/-- Evaluation at the basepoint `0 ∈ S¹`. -/
def loopEv {X : Type u} [TopologicalSpace X] (γ : FreeLoop X) : X :=
  γ 0

/-- Constant-loop section `X → Map(S¹, X)`. -/
def constLoop {X : Type u} [TopologicalSpace X] (x : X) : FreeLoop X :=
  ContinuousMap.const _ x

/-- Batalin-Vilkovisky bracket `[a, b]_Δ = Δ(ab) - Δ(a) b - a Δ(b)`. -/
def bvBracket {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (Δ : A →ₗ[R] A) (a b : A) : A :=
  Δ (a * b) - Δ a * b - a * Δ b

theorem main : (∀ (X : Type u) [TopologicalSpace X], (∀ γ : FreeLoop X, loopRot 0 γ = γ) ∧ (∀ θ₁ θ₂ : AddCircle (1 : ℝ), ∀ γ : FreeLoop X, loopRot (θ₁ + θ₂) γ = loopRot θ₁ (loopRot θ₂ γ)) ∧ (∀ (θ : AddCircle (1 : ℝ)) (x : X), loopRot θ (constLoop x) = constLoop x) ∧ Continuous (loopEv (X := X)) ∧ (∀ x : X, loopEv (constLoop x) = x) ∧ Function.Surjective (loopEv (X := X))) ∧ (∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (Δ : A →ₗ[R] A), (∀ a : A, Δ (Δ a) = 0) → ∀ a b : A, bvBracket Δ a b = bvBracket Δ b a ∧ Δ (a * b) = bvBracket Δ a b + Δ a * b + a * Δ b ∧ (Δ 1 = 0 → bvBracket Δ 1 b = 0 ∧ bvBracket Δ a 1 = 0) ∧ Δ (bvBracket Δ a b) = -Δ (Δ a * b) - Δ (a * Δ b)) := by sorry

end OMA.S_mo_420211
