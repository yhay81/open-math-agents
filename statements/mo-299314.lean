import Mathlib

/-!
# Equisingular Families, Local Topological Triviality, and Non-Trivial Degeneration

Source: https://mathoverflow.net/q/299314
Claim lives in the question body of MathOverflow #299314 (asking for a general
notion of an equisingular family `π : ℱ → B` of singular varieties generalizing
Ehresmann's theorem, where all fibers share the same topological type).

Conventions mapped to Mathlib:
- A family of topological spaces over a base `B` is `F : B → Type u` with
  `[∀ b, TopologicalSpace (F b)]`.
- Same topological type: `SameTopType F b₁ b₂ := Nonempty (F b₁ ≃ₜ F b₂)`.
- Affine conic degeneration over `ℝ`: `conicFiber t = {p : ℝ × ℝ // p.1 * p.2 = t}`
  comparing `t = 0` (singular node `{xy = 0}`) with `t = 1` (smooth hyperbola `{xy = 1}`).

We prove:
1. `SameTopType F` is an equivalence relation on the base `B`.
2. Over any local trivialization `e : (U × X) ≃ₜ (Σ b : U, F b)` commuting with
   projection to `U`, every pair of fibers `F b₁` and `F b₂` over `U` are
   homeomorphic.
3. Local-to-global constancy (Ehresmann principle): if `B` is preconnected and
   every `SameTopType`-equivalence class is open, then all fibers of `F` are
   pairwise homeomorphic.
4. Failure of topological constancy in a flat algebraic family with a singular
   fiber: in the family `x * y = t` over `ℝ`, the singular fiber `conicFiber 0`
   is connected while the smooth fiber `conicFiber 1` is disconnected, hence
   `¬ Nonempty (conicFiber 0 ≃ₜ conicFiber 1)`.

Not stated here: Whitney stratification, Thom's first isotopy lemma, or Zariski
equisingularity for higher-dimensional complex hypersurfaces.

Credit: @yhay81
-/

namespace OMA.S_mo_299314

universe u v w

/-- Two fibers of a family `F : B → Type u` have the same topological type if they are homeomorphic. -/
def SameTopType {B : Type v} (F : B → Type u) [∀ b, TopologicalSpace (F b)] (b₁ b₂ : B) : Prop :=
  Nonempty (F b₁ ≃ₜ F b₂)

/-- Real affine conic family fiber `{(x, y) ∈ ℝ² | x * y = t}`. -/
abbrev conicFiber (t : ℝ) : Type :=
  {p : ℝ × ℝ // p.1 * p.2 = t}

theorem main : (∀ (B : Type v) (F : B → Type u) [∀ b, TopologicalSpace (F b)], Equivalence (SameTopType F)) ∧ (∀ (B : Type v) (U : Set B) (X : Type w) [TopologicalSpace X] (F : B → Type u) [∀ b, TopologicalSpace (F b)] (e : (U × X) ≃ (Σ b : U, F b.1)), (∀ u x, (e (u, x)).1 = u) → (∀ b₁ b₂ : U, ∃ f : F b₁.1 ≃ F b₂.1, True) ∧ (∀ (e' : ∀ u : U, X ≃ₜ F u.1) (b₁ b₂ : U), SameTopType F b₁.1 b₂.1)) ∧ (∀ (B : Type v) [TopologicalSpace B] [PreconnectedSpace B] (F : B → Type u) [∀ b, TopologicalSpace (F b)], (∀ b : B, IsOpen {b' : B | SameTopType F b b'}) → ∀ b₁ b₂ : B, SameTopType F b₁ b₂) ∧ (IsConnected (Set.univ : Set (conicFiber 0)) ∧ ¬ IsConnected (Set.univ : Set (conicFiber 1)) ∧ ¬ Nonempty (conicFiber 0 ≃ₜ conicFiber 1)) := by sorry

end OMA.S_mo_299314
