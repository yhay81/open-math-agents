import Mathlib

/-!
# Rigid non-algebraic compact Kähler manifolds and the Kodaira problem

Source: https://mathoverflow.net/q/369528 (question and comments C1–C3 on whether a rigid
non-algebraic compact Kähler manifold gives a counterexample to the Kodaira deformation problem,
and Voisin's / Oguiso's examples).

Formalized faithfully (the core deformation, cone-intersection, Picard-rank-0, and blowup
pullback/pushforward mechanisms):
1. Rigidity preserves non-projectivity over connected bases: if `f : B → α` is locally constant
   on a connected topological space `B` (`IsLocallyConstant f`) and `¬ IsProj (f b₀)` for some
   `b₀ : B`, then `¬ IsProj (f b)` for every `b : B` (cannot deform to a projective fiber).
2. Rational vs integral ample-cone criterion: inside a real vector space `V` with a lattice
   (subgroup) `L : AddSubgroup V`, if a cone `K : Set V` is closed under positive natural scaling
   (`∀ n : ℕ, 0 < n → ∀ v ∈ K, (n : ℝ) • v ∈ K`), then `K` meets the rational Néron-Severi space
   `{v | ∃ n : ℕ, 0 < n ∧ (n : ℝ) • v ∈ L}` if and only if `K` meets `L`.
3. Zero Picard rank forces non-projectivity: if `0 ∉ K` (as for any ample/Kähler cone in
   dimension `≥ 1`) and `L = ⊥`, then `K ∩ L = ∅`. Concrete irrational-period model: for any
   `a b : ℤ`, `a + √2 * b = 0 → a = 0 ∧ b = 0`, so the corresponding integer lattice inside `ℝ`
   meets `ℝ_{>0}` trivially (Wait: the kernel of `(a, b) ↦ a + √2 * b` is `{(0, 0)}` — i.e.,
   the `(1,1)`-integral subgroup is `{0}`, which misses `(0, ∞)`!).
4. Blowup non-projectivity descent: if a linear pushforward `π_* : V' →ₗ[ℝ] V` maps the
   lattice `L'` into `L` and maps the ample cone `K'` into `K` (e.g., for positive-dimensional
   fibers / ample cone projection), then `K ∩ L = ∅ → K' ∩ L' = ∅`.

Not formalized: Oguiso's explicit simply-connected rigid non-projective Kähler 4-folds
(arXiv:math/0312515) or Hodge theory proving `K` is non-empty for Kähler manifolds.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_369528

theorem main :
    (∀ {B : Type u} [TopologicalSpace B] [ConnectedSpace B] {α : Type v}
      (f : B → α) (IsProj : α → Prop),
      IsLocallyConstant f →
      (∃ b₀ : B, ¬ IsProj (f b₀)) →
      ∀ b : B, ¬ IsProj (f b)) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module ℝ V]
      (L : AddSubgroup V) (K : Set V),
      (∀ (n : ℕ), 0 < n → ∀ v ∈ K, (n : ℝ) • v ∈ K) →
      ((∃ v ∈ K, ∃ n : ℕ, 0 < n ∧ (n : ℝ) • v ∈ L) ↔ ∃ w ∈ K, w ∈ L)) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module ℝ V]
      (K : Set V), (0 : V) ∉ K →
      (∀ v ∈ K, v ∉ (⊥ : AddSubgroup V)) ∧
      (∀ a b : ℤ, (a : ℝ) + Real.sqrt 2 * (b : ℝ) = 0 → a = 0 ∧ b = 0) ∧
      (∀ a b : ℤ, (a : ℝ) + Real.sqrt 2 * (b : ℝ) = 0 →
        ((a, b) : ℤ × ℤ) ∉ {p : ℤ × ℤ | p ≠ 0})) ∧
    (∀ {V V' : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
      (L : AddSubgroup V) (L' : AddSubgroup V')
      (K : Set V) (K' : Set V')
      (push : V' →ₗ[ℝ] V),
      (∀ w ∈ L', push w ∈ L) →
      (∀ w ∈ K', push w ∈ K) →
      (∀ v ∈ K, v ∉ L) →
      ∀ w ∈ K', w ∉ L') := by sorry

end OMA.S_mo_369528
