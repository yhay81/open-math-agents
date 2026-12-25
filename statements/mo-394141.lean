import Mathlib

/-!
# Pushout over Initial Object as Coproduct and Free Monad-Algebra Universal Property

Source: https://mathoverflow.net/q/394141 (question body and comment C0).

The question studies the free product `A * B = A ⊔_∅ B` of two algebras over a
monad `M` in an `∞`-category `C` (where the initial object `∅` is preserved by
`M`), asking about a bar-resolution model.

We formalize the two exact categorical universal properties underlying this
construction:
1. Pushout over an initial object equals the binary coproduct: in any category
   `C` with an initial object `I` (`Limits.IsInitial I`), for any objects
   `A, B, Z : C` and morphisms `f : A ⟶ Z`, `g : B ⟶ Z`, the span square
   `I → A → Z` and `I → B → Z` commutes automatically, so the set of cocones
   over the span `A ← I → B` with vertex `Z` is in canonical bijection with
   `(A ⟶ Z) × (B ⟶ Z)`.
2. Free algebra universal property for any monad `(M, η, μ)` on `Type u`
   (with functorial map `mapM`, unit `η`, multiplication `μ`, associativity,
   and left/right unit laws): for any `M`-algebra `(A, act : M A → A)` (obeying
   `act ∘ η A = id` and `act ∘ mapM act = act ∘ μ A`) and any function
   `f : X → A`, the induced map `f_hat = act ∘ mapM f : M X → A` is the
   **unique** `M`-algebra homomorphism satisfying `f_hat ∘ η X = f`.

Not stated: `∞`-categories, polynomial monads, Batanin-Berger model structures,
and weighted simplicial bar resolutions.

Credit: @yhay81
-/

namespace OMA.S_mo_394141

open CategoryTheory CategoryTheory.Limits

universe u

theorem main : (∀ (C : Type u) [Category.{u} C] (I A B Z : C) (hI : IsInitial I), ∀ (f : A ⟶ Z) (g : B ⟶ Z), hI.to A ≫ f = hI.to B ≫ g) ∧ (∀ (C : Type u) [Category.{u} C] (I A B Z : C) (hI : IsInitial I), Nonempty ({ p : (A ⟶ Z) × (B ⟶ Z) // hI.to A ≫ p.1 = hI.to B ≫ p.2 } ≃ (A ⟶ Z) × (B ⟶ Z))) ∧ (∀ (M : Type u → Type u) (mapM : ∀ {α β : Type u}, (α → β) → M α → M β) (η : ∀ {α : Type u}, α → M α) (μ : ∀ {α : Type u}, M (M α) → M α), (∀ {α β γ : Type u} (f : α → β) (g : β → γ) (x : M α), mapM g (mapM f x) = mapM (g ∘ f) x) → (∀ {α β : Type u} (f : α → β) (a : α), mapM f (η a) = η (f a)) → (∀ {α β : Type u} (f : α → β) (y : M (M α)), mapM f (μ y) = μ (mapM (mapM f) y)) → (∀ {α : Type u} (x : M α), μ (mapM η x) = x) → ∀ (X A : Type u) (act : M A → A) (f : X → A), (∀ a : A, act (η a) = a) → (∀ y : M (M A), act (mapM act y) = act (μ y)) → ∃! fh : M X → A, (∀ x : X, fh (η x) = f x) ∧ (∀ y : M (M X), fh (μ y) = act (mapM fh y))) := by sorry

end OMA.S_mo_394141
