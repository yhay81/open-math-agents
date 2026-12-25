import Mathlib

/-!
# Affine Weyl Groups as Infinite Affine Isometry Groups vs. Finite Weyl Groups (MO 456154)

Source: https://mathoverflow.net/q/456154
Claims live in Comments C[0]–C[1]:
- Comments C[0]–C[1] explain that "affine" in affine Grassmannian comes from affine Lie
  algebras/groups whose Weyl groups are non-finite groups acting by affine transformations on a
  Euclidean space (in contrast to finite Weyl groups, which act linearly/orthogonally on spheres).

Conventions mapped to Mathlib:
- **General semidirect product `W ⋉ L` acting by affine isometries**: for any real inner product
  space `E : Type u` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`), any group `W` acting on
  `E` by linear isometries (`ρ : W →* (E ≃ₗᵢ[ℝ] E)`), and any `W`-stable additive subgroup
  `L : AddSubgroup E` (`∀ w : W, ∀ t ∈ L, ρ w t ∈ L`):
  - The pairs `(w, t)` (`w : W`, `t : L`) form a group under `(w₁, t₁) * (w₂, t₂) = (w₁ * w₂, t₁ + ρ w₁ t₂)`.
  - The map `affAct (w, t) x := ρ w x + t.1` is a group action by Euclidean isometries
    (`‖affAct g x - affAct g y‖ = ‖x - y‖`), faithful when `ρ` is faithful.
  - Whenever `W` is finite and `L` contains a nonzero vector `t₀ ≠ 0`, `W × L` is **infinite**,
    whereas `W` alone preserves every sphere `{x : E | ‖x‖ = r}`.
- **Concrete type `A₁` realization (infinite dihedral group `D_∞`)**: on `ℝ`, take the linear
  reflection `s₁ x := -x` and the affine reflection `s₀ x := 2 - x`. Then:
  1. `s₁` and `s₀` are involutive isometries (`s₁ ∘ s₁ = id`, `s₀ ∘ s₀ = id`, preserve `|x - y|`).
  2. Their composition `T x := s₀ (s₁ x)` is the translation `x ↦ x + 2`, whose integer iterates
     `x ↦ x + 2 * k` (`k : ℤ`) are all distinct (showing `W_aff(A₁)` is infinite) and have no
     common fixed point.
  3. **Fundamental alcove `[0, 1]`**: every `x : ℝ` is mapped into `Set.Icc 0 1` by some element
     of the form `x ↦ x - 2 * k` or `x ↦ -(x - 2 * k)` (`k : ℤ`), whereas the finite Weyl group
     `{id, s₁}` has order `2`, fixes `0`, and preserves every sphere `{x : ℝ | |x| = r}`.

What is not stated: the affine Grassmannian `Gr_G = G(K)/G(O)` as an ind-scheme, affine
buildings, or Kac–Moody algebras.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_456154

/-- Affine action `x ↦ ρ w x + t.1` of a pair `(w, t) ∈ W ⋉ L` on `E`. -/
def affAct {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Type v} [Group W] (ρ : W →* (E ≃ₗᵢ[ℝ] E)) (L : AddSubgroup E)
    (g : W × L) (x : E) : E :=
  ρ g.1 x + g.2.1

/-- Linear reflection `s₁(x) = -x` generating the finite Weyl group `W(A₁)`. -/
def s1 (x : ℝ) : ℝ := -x

/-- Affine reflection `s₀(x) = 2 - x` generating (with `s₁`) the affine Weyl group `W_aff(A₁)`. -/
def s0 (x : ℝ) : ℝ := 2 - x

/-- Affine isometry action of `W ⋉ L` (faithful and infinite for nonzero `L`, while `W` preserves
spheres) and the concrete type `A₁` affine Weyl group `⟨s₀, s₁⟩` with translation `s₀ ∘ s₁`,
infinite orbit, no global fixed point, and fundamental alcove `[0, 1]`. -/
theorem main : (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Type v) [Group W] (ρ : W →* (E ≃ₗᵢ[ℝ] E)) (L : AddSubgroup E) (hstab : ∀ (w : W) (t : L), ρ w t.1 ∈ L), (∀ g : W × L, ∀ x y : E, ‖affAct ρ L g x - affAct ρ L g y‖ = ‖x - y‖) ∧ (∀ (w₁ w₂ : W) (t₁ t₂ : L) (x : E), affAct ρ L (w₁ * w₂, ⟨t₁.1 + ρ w₁ t₂.1, L.add_mem t₁.2 (hstab w₁ t₂)⟩) x = affAct ρ L (w₁, t₁) (affAct ρ L (w₂, t₂) x)) ∧ (Function.Injective ρ → ∀ g₁ g₂ : W × L, (∀ x : E, affAct ρ L g₁ x = affAct ρ L g₂ x) → g₁ = g₂) ∧ (∀ (w : W) (r : ℝ) (x : E), ‖x‖ = r → ‖ρ w x‖ = r) ∧ ((∃ t₀ : L, t₀.1 ≠ 0) → Infinite (W × L))) ∧ ((∀ x : ℝ, s1 (s1 x) = x) ∧ (∀ x : ℝ, s0 (s0 x) = x) ∧ (∀ x y : ℝ, |s1 x - s1 y| = |x - y|) ∧ (∀ x y : ℝ, |s0 x - s0 y| = |x - y|) ∧ (∀ x : ℝ, s0 (s1 x) = x + 2) ∧ (∀ k₁ k₂ : ℤ, (fun x : ℝ => x + 2 * (k₁ : ℝ)) = (fun x : ℝ => x + 2 * (k₂ : ℝ)) → k₁ = k₂) ∧ (¬ ∃ x : ℝ, s1 x = x ∧ s0 x = x) ∧ (∀ x : ℝ, ∃ k : ℤ, (x - 2 * (k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ∨ (2 * (k : ℝ) - x) ∈ Set.Icc (0 : ℝ) 1)) := by sorry

end OMA.S_mo_456154