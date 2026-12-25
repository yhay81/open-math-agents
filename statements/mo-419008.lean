import Mathlib

/-!
# Exterior multiplication by a closed even-degree form induces a map on cohomology

Source: https://mathoverflow.net/q/419008 (question body).

Given a compact submanifold `Z ⊂ U` of codimension `r`, the question says that
the Gysin homomorphism is realizable if there is a form `η ∈ Λ^{r,r}(U)` (of
even total degree `2r`) such that wedging `η ∧ -` induces `g` on de Rham
cohomology.

Conventions mapped to Mathlib:
- Model the de Rham complex `(Λ^*(U), d)` by a `ℤ`-graded `k`-algebra `A`
  (`deg : ℕ → Submodule k A`, `[Field k]`) with a linear differential
  `d : A →ₗ[k] A` satisfying `d ∘ d = 0` and the graded Leibniz rule:
  for homogeneous `η ∈ deg p` and `ω : A`, `d (η * ω) = (d η) * ω + (-1)^p • (η * d ω)`.
- For an element `η ∈ deg (2 * r)` that is closed (`d η = 0`):
  we prove that the left multiplication operator `wedge η : ω ↦ η * ω`
  (1) is `k`-linear,
  (2) is a chain map: `d (η * ω) = η * d ω` for all `ω : A`,
  (3) maps cocycles (`LinearMap.ker d`) into cocycles,
  (4) maps coboundaries (`LinearMap.range d`) into coboundaries,
  and (5) therefore induces a well-defined `k`-linear map on cohomology
      `LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype`
      (sending `[ω] ↦ [η * ω]`).

Not formalized: holomorphic vector bundles, Chern-Weil curvature forms, or
compactly supported de Rham cohomology on Kähler tubular neighborhoods.

Credit: @yhay81
-/

namespace OMA.S_mo_419008

universe u v

theorem main : ∀ {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A] (d : A →ₗ[k] A) (η : A) (r : ℕ), d η = 0 → (∀ ω : A, d (η * ω) = d η * ω + ((-1 : k) ^ (2 * r)) • (η * d ω)) → (∀ ω : A, d (η * ω) = η * d ω) ∧ (∀ ω ∈ LinearMap.ker d, η * ω ∈ LinearMap.ker d) ∧ (∀ ω ∈ LinearMap.range d, η * ω ∈ LinearMap.range d) ∧ (∃ g : (LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype) →ₗ[k] (LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype), ∀ ω : LinearMap.ker d, ∃ hω : η * ω.1 ∈ LinearMap.ker d, g (Submodule.Quotient.mk ω) = Submodule.Quotient.mk ⟨η * ω.1, hω⟩) := by sorry

end OMA.S_mo_419008
