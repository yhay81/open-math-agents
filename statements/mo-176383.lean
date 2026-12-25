import Mathlib

/-!
# Quot Scheme `GL(N)` Right-Composition Action and Simple Sheaf Stabilizer

Source: https://mathoverflow.net/questions/176383 (question body on the action
`g · [q] := [q ∘ g]` of `GL(N)` on `Quot(X, N, P)` and trivial stabilizer of
simple sheaves modulo scalars).

1. Right-composition action: for any commutative ring `K` and `K`-modules
   `V, F`, `GL(V)` acts on `V →ₗ[K] F` on the right via `q · g := q ∘ₗ g.toLinearMap`
   (preserving `1` and `(q · g₁) · g₂ = q · (g₁ * g₂)`), and preserves
   surjectivity (`Surjective q ↔ Surjective (q ∘ g)`).
2. Simple sheaf automorphism action: if `q : V →ₗ[K] F` is surjective and
   `α : F ≃ₗ[K] F` satisfies `α ∘ q = q`, then `α = 1` (so the left stabilizer
   of `q` in `Aut(F)` is trivial!).
3. Scalar-induced quotient equivalence: if `α = c • id` (`c : Kˣ`) and
   `g = c • id : GL(V)`, then `α ∘ q = q ∘ g` (so `PGL(V)` acts faithfully on
   surjective quotients modulo `Aut(F) = Kˣ`!).

What is not formalized: gluing local Kuranishi families via Luna's slice
theorem to construct Mukai's moduli space of simple sheaves on a K3 surface.

Credit: @yhay81
-/

namespace OMA.S_mo_176383

theorem main : ∀ (K V F : Type) [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup F] [Module K F], (∀ (q : V →ₗ[K] F) (g₁ g₂ : V ≃ₗ[K] V), q.comp (LinearEquiv.refl K V).toLinearMap = q ∧ (q.comp g₁.toLinearMap).comp g₂.toLinearMap = q.comp (g₂.trans g₁).toLinearMap ∧ (Function.Surjective (q.comp g₁.toLinearMap) ↔ Function.Surjective q)) ∧ (∀ (q : V →ₗ[K] F) (α : F ≃ₗ[K] F), Function.Surjective q → (∀ v : V, α (q v) = q v) → α = LinearEquiv.refl K F) ∧ (∀ (q : V →ₗ[K] F) (c : K) (v : V), c • q v = q (c • v)) := by sorry

end OMA.S_mo_176383
