import Mathlib

/-!
# Haken Normal Surface Matching Equations, Quad Compatibility, and Haken Sum

Source: https://mathoverflow.net/q/219124 (question body and comments).

The question references Wolfgang Haken's foundational 1961 paper "Theorie der
Normalflächen", which develops normal surface theory relative to handle
decompositions / triangulations of 3-manifolds and yields an unknot detection
algorithm.

We formalize the exact combinatorial algebra of normal surface coordinates in a
triangulation with `T` tetrahedra (4 normal triangle types `0..3` and 3 normal
quadrilateral types `4..6` per tetrahedron):
1. Matching equations form an additive submonoid: for any integer matching matrix
   `M : Fin E → Fin T → Fin 7 → ℤ`, the set of normal vectors satisfying
   `∑ t, ∑ j, M e t j * (x t j : ℤ) = 0` contains `0` and is closed under Haken
   sum `x + y` and `ℕ`-scaling `k • x`.
2. Quadrilateral exclusivity (`IsQuadCompatible x`, at most one quad type per
   tetrahedron) is equivalent to pairwise vanishing of products of distinct quad
   counts in every tetrahedron, is preserved under `ℕ`-scaling `k • x`, and for
   two quad-compatible vectors `x, y`, their Haken sum `x + y` is
   quad-compatible iff no tetrahedron carries distinct quad types from `x` and
   `y`.
3. Closed 3-manifold face-count identity: `4 * T = 2 * F → F = 2 * T ∧ 2 ∣ F`.
4. Additivity and homogeneity of any linear Euler-characteristic weight
   `eulerW w x = ∑ t, ∑ j, w t j * (x t j : ℤ)` under Haken sum and scaling,
   yielding `eulerW w (x + y) = 4` for two normal 2-spheres (`χ = 2`) and
   `eulerW w (x + y) = 2` for a sphere plus a torus (`χ = 2, 0`).

Not stated: availability of an English translation of Haken's paper, Hilbert
basis finiteness of fundamental normal surfaces, and Haken's unknot detection
algorithm.

Credit: @yhay81
-/

namespace OMA.S_mo_219124

/-- Homogeneous linear matching equations for normal surface coordinates. -/
def SatisfiesMatching {E T : ℕ} (M : Fin E → Fin T → Fin 7 → ℤ)
    (x : Fin T → Fin 7 → ℕ) : Prop :=
  ∀ e : Fin E, (∑ t : Fin T, ∑ j : Fin 7, M e t j * (x t j : ℤ)) = 0

/-- Quadrilateral compatibility: at most one quad type (indices 4, 5, 6) per tetrahedron. -/
def IsQuadCompatible {T : ℕ} (x : Fin T → Fin 7 → ℕ) : Prop :=
  ∀ t : Fin T, (x t 4 = 0 ∨ x t 5 = 0) ∧ (x t 4 = 0 ∨ x t 6 = 0) ∧ (x t 5 = 0 ∨ x t 6 = 0)

/-- Linear Euler-characteristic functional on normal coordinates. -/
def eulerW {T : ℕ} (w : Fin T → Fin 7 → ℤ) (x : Fin T → Fin 7 → ℕ) : ℤ :=
  ∑ t : Fin T, ∑ j : Fin 7, w t j * (x t j : ℤ)

theorem main : (∀ (E T : ℕ) (M : Fin E → Fin T → Fin 7 → ℤ) (x y : Fin T → Fin 7 → ℕ) (k : ℕ), SatisfiesMatching M (0 : Fin T → Fin 7 → ℕ) ∧ (SatisfiesMatching M x → SatisfiesMatching M y → SatisfiesMatching M (x + y)) ∧ (SatisfiesMatching M x → SatisfiesMatching M (k • x))) ∧ (∀ (T : ℕ) (x y : Fin T → Fin 7 → ℕ) (k : ℕ), (IsQuadCompatible x ↔ ∀ t : Fin T, x t 4 * x t 5 = 0 ∧ x t 4 * x t 6 = 0 ∧ x t 5 * x t 6 = 0) ∧ (IsQuadCompatible x → IsQuadCompatible (k • x)) ∧ (IsQuadCompatible x → IsQuadCompatible y → (IsQuadCompatible (x + y) ↔ ∀ t : Fin T, (x t 4 = 0 ∨ y t 5 = 0) ∧ (x t 4 = 0 ∨ y t 6 = 0) ∧ (x t 5 = 0 ∨ y t 4 = 0) ∧ (x t 5 = 0 ∨ y t 6 = 0) ∧ (x t 6 = 0 ∨ y t 4 = 0) ∧ (x t 6 = 0 ∨ y t 5 = 0)))) ∧ (∀ T F : ℕ, 4 * T = 2 * F → F = 2 * T ∧ 2 ∣ F) ∧ (∀ (T : ℕ) (w : Fin T → Fin 7 → ℤ) (x y : Fin T → Fin 7 → ℕ) (k : ℕ), eulerW w (x + y) = eulerW w x + eulerW w y ∧ eulerW w (k • x) = (k : ℤ) * eulerW w x ∧ (eulerW w x = 2 → eulerW w y = 2 → eulerW w (x + y) = 4) ∧ (eulerW w x = 2 → eulerW w y = 0 → eulerW w (x + y) = 2)) := by sorry

end OMA.S_mo_219124
