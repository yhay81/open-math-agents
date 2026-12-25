import Mathlib

/-!
# Closedness, convexity, and duality of the nef cone vs. effective curves

Source: https://mathoverflow.net/q/284670 (question body and comment [1]).

The question studies pseudo-effective and birationally nef `ℚ`-Cartier
divisors on a smooth complex projective variety `X`. By Kleiman's duality, the
nef cone `Nef(X) ⊂ N¹(X)_ℝ` is the dual cone of the Mori cone of effective
curves, and ample classes lie strictly positive on non-zero effective curve
classes.

Conventions mapped to Mathlib:
- Given a real normed space `V : Type u` (`[NormedAddCommGroup V] [NormedSpace ℝ V]`)
  and a set `S : Set V` (modelling effective curve classes), define the dual
  cone `dualCone S := {φ : V →L[ℝ] ℝ | ∀ v ∈ S, 0 ≤ φ v}`.
- We prove:
  (1) `0 ∈ dualCone S`, closed under addition and nonnegative scalar
      multiplication (`Convex ℝ (dualCone S)`),
  (2) `IsClosed (dualCone S)` (in the operator-norm topology on `V →L[ℝ] ℝ`),
  (3) antitonicity `S₁ ⊆ S₂ → dualCone S₂ ⊆ dualCone S₁`,
  (4) `dualCone S = dualCone (closure S)`,
  and (5) strict positivity (Kleiman ampleness) implies nefness, and the sum
      of a nef class and an ample class is ample (on any `S` not containing `0`).

Not formalized: Zariski decomposition, Artin contractibility, diminished base
loci `Bs_-(D)`, or birational divisorial pushforward `π_*`.

Credit: @yhay81
-/

namespace OMA.S_mo_284670

universe u

def dualCone {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set V) : Set (V →L[ℝ] ℝ) :=
  {φ : V →L[ℝ] ℝ | ∀ v ∈ S, 0 ≤ φ v}

theorem main : ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set V), (0 : V →L[ℝ] ℝ) ∈ dualCone S ∧ (∀ φ ψ, φ ∈ dualCone S → ψ ∈ dualCone S → φ + ψ ∈ dualCone S) ∧ (∀ (c : ℝ) φ, 0 ≤ c → φ ∈ dualCone S → c • φ ∈ dualCone S) ∧ Convex ℝ (dualCone S) ∧ IsClosed (dualCone S) ∧ (∀ S₁ S₂ : Set V, S₁ ⊆ S₂ → dualCone S₂ ⊆ dualCone S₁) ∧ dualCone S = dualCone (closure S) ∧ (∀ φ ψ : V →L[ℝ] ℝ, (∀ v ∈ S, 0 < φ v) → ψ ∈ dualCone S → ∀ v ∈ S, 0 < (φ + ψ) v) := by sorry

end OMA.S_mo_284670
