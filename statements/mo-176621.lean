import Mathlib

/-!
# Thom Bifurcation-Crossing Complexity Metric and Basepoint Stability

Source: https://mathoverflow.net/q/176621 (question body).

The question asks about R. Thom's proposed complexity of a mapping (form)
between manifolds in *Structural Stability and Morphogenesis*: the minimal
number of intersections with the bifurcation set along a path joining the
mapping to a chosen ground mapping.

We formalize the exact combinatorial path-metric axioms of Thom's bifurcation
complexity for any symmetric crossing relation `step : X → X → Prop` (modeling
a single transverse intersection with the bifurcation set):
1. Inductive `k`-crossing reachability `ReachIn step k x y`, and minimal
   crossing complexity `thomDist step x y = sInf { k : ℕ | ReachIn step k x y }`.
2. Zero complexity: `thomDist step x x = 0`, and for every pair connected by a
   path (`∃ k, ReachIn step k x y`), `thomDist step x y = 0 ↔ x = y`.
3. Symmetry: if `step` is symmetric, then `ReachIn step k x y ↔ ReachIn step k y x`
   and `thomDist step x y = thomDist step y x`.
4. Triangle inequality (subadditivity): if `x` reaches `y` and `y` reaches `z`,
   then `thomDist step x z ≤ thomDist step x y + thomDist step y z`.
5. Ground-mapping change stability: for any two ground mappings `g₀, g₁` and
   any mapping `f` mutually reachable with them,
   `|(thomDist step g₁ f : ℤ) - (thomDist step g₀ f : ℤ)| ≤ (thomDist step g₀ g₁ : ℤ)`.

Not stated: infinite-dimensional mapping spaces, Thom-Boardman bifurcation
sets, and Morse/singularity-theoretic transversality.

Credit: @yhay81
-/

namespace OMA.S_mo_176621

universe u

/-- `y` is reachable from `x` by exactly `k` bifurcation crossings `step`. -/
inductive ReachIn {X : Type u} (step : X → X → Prop) : ℕ → X → X → Prop
  | refl (x : X) : ReachIn step 0 x x
  | tail {k : ℕ} {x y z : X} : ReachIn step k x y → step y z → ReachIn step (k + 1) x z

/-- Minimal number of bifurcation crossings joining `x` to `y`. -/
noncomputable def thomDist {X : Type u} (step : X → X → Prop) (x y : X) : ℕ :=
  sInf { k : ℕ | ReachIn step k x y }

theorem main : ∀ (X : Type u) (step : X → X → Prop), (∀ x y : X, step x y → step y x) → (∀ x : X, thomDist step x x = 0) ∧ (∀ x y : X, (∃ k : ℕ, ReachIn step k x y) → (thomDist step x y = 0 ↔ x = y)) ∧ (∀ x y : X, thomDist step x y = thomDist step y x) ∧ (∀ x y z : X, (∃ k : ℕ, ReachIn step k x y) → (∃ k : ℕ, ReachIn step k y z) → thomDist step x z ≤ thomDist step x y + thomDist step y z) ∧ (∀ g₀ g₁ f : X, (∃ k : ℕ, ReachIn step k g₀ g₁) → (∃ k : ℕ, ReachIn step k g₀ f) → |(thomDist step g₁ f : ℤ) - (thomDist step g₀ f : ℤ)| ≤ (thomDist step g₀ g₁ : ℤ)) := by sorry

end OMA.S_mo_176621
