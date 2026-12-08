import Mathlib.LinearAlgebra.Prod

/-!
# Cross-effect splitting for a zero-preserving endofunctor of `R`-modules

Source: https://mathoverflow.net/questions/362283 (question body).

In the context of additivization of non-additive endofunctors `F` of an abelian category,
the question defines the cross-effect `F(A | B) := ker(F(A ⊕ B) → F(A) ⊕ F(B))` via the
canonical projections `A ⊕ B → A` and `A ⊕ B → B`.

Here we formalize the fundamental cross-effect direct-sum splitting for any (not necessarily
additive) endofunctor `F` of the category of left `R`-modules that preserves zero morphisms
(`F(0) = 0`): for any two `R`-modules `A` and `B`, letting
`p : F(A × B) →ₗ[R] F(A) × F(B)` be `(F(fst), F(snd))` and
`s : F(A) × F(B) →ₗ[R] F(A × B)` be `(a, b) ↦ F(inl)(a) + F(inr)(b)`:
1. `s` is an `R`-linear right inverse (section) of `p`, i.e. `p ∘ₗ s = LinearMap.id`.
2. Consequently, `F(A × B) ≃ₗ[R] (F(A) × F(B)) × LinearMap.ker p`, and `Function.Bijective p`
   holds if and only if `LinearMap.ker p = ⊥`.

Credit: @yhay81

Not stated here: the additivization functor `F^add` or Lemma 2.9 of Baues-Jibladze-Tonks.
-/

namespace OMA.S_mo_362283

/-- The canonical projection `F(A × B) →ₗ[R] F(A) × F(B)` induced by `fst` and `snd`. -/
def crossProj {R : Type} [Ring R]
    (F : ∀ (M : Type) [AddCommGroup M] [Module R M], Type)
    [∀ (M : Type) [AddCommGroup M] [Module R M], AddCommGroup (F M)]
    [∀ (M : Type) [AddCommGroup M] [Module R M], Module R (F M)]
    (Fmap : ∀ {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
      (M →ₗ[R] N) → (F M →ₗ[R] F N))
    (A B : Type) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    F (A × B) →ₗ[R] F A × F B :=
  LinearMap.prod (Fmap (LinearMap.fst R A B)) (Fmap (LinearMap.snd R A B))

/-- The canonical section `F(A) × F(B) →ₗ[R] F(A × B)` induced by `inl` and `inr`. -/
def crossSect {R : Type} [Ring R]
    (F : ∀ (M : Type) [AddCommGroup M] [Module R M], Type)
    [∀ (M : Type) [AddCommGroup M] [Module R M], AddCommGroup (F M)]
    [∀ (M : Type) [AddCommGroup M] [Module R M], Module R (F M)]
    (Fmap : ∀ {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
      (M →ₗ[R] N) → (F M →ₗ[R] F N))
    (A B : Type) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    F A × F B →ₗ[R] F (A × B) :=
  (Fmap (LinearMap.inl R A B)).comp (LinearMap.fst R (F A) (F B)) +
  (Fmap (LinearMap.inr R A B)).comp (LinearMap.snd R (F A) (F B))

theorem main :
    ∀ (R : Type) [Ring R]
      (F : ∀ (M : Type) [AddCommGroup M] [Module R M], Type)
      [∀ (M : Type) [AddCommGroup M] [Module R M], AddCommGroup (F M)]
      [∀ (M : Type) [AddCommGroup M] [Module R M], Module R (F M)]
      (Fmap : ∀ {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
        (M →ₗ[R] N) → (F M →ₗ[R] F N)),
      (∀ (M : Type) [AddCommGroup M] [Module R M], Fmap (LinearMap.id (R := R) (M := M)) = LinearMap.id) →
      (∀ (M N P : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
          [AddCommGroup P] [Module R P] (g : N →ₗ[R] P) (f : M →ₗ[R] N),
        Fmap (g.comp f) = (Fmap g).comp (Fmap f)) →
      (∀ (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
        Fmap (0 : M →ₗ[R] N) = 0) →
      ∀ (A B : Type) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B],
        (crossProj F Fmap A B).comp (crossSect F Fmap A B) = LinearMap.id ∧
        Nonempty (F (A × B) ≃ₗ[R] (F A × F B) × LinearMap.ker (crossProj F Fmap A B)) ∧
        (Function.Bijective (crossProj F Fmap A B) ↔ LinearMap.ker (crossProj F Fmap A B) = ⊥) := by
  sorry

end OMA.S_mo_362283
