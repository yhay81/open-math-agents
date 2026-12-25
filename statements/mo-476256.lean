/-
External tensor-product decomposition for sheaves with zero microsupport in the ℝ-direction

Source: https://mathoverflow.net/questions/476256
For a smooth manifold X and G ∈ D^b(X × ℝ) with singular support
SS(G) ⊂ T^* X × 0_ℝ, the question asks how to show G ≅ H ⊠ k_ℝ
(comments cite Kashiwara–Schapira Prop. 5.2.3 / Prop. 5.4.5).

We formalize the exact analytic, topological, and presheaf-level core of
this decomposition theorem:
1. Smooth/analytic vanishing in the ℝ-direction:
   For ANY function f : X × ℝ → ℝ with ∂_t f(x, t) = 0 everywhere, f factors
   uniquely through Prod.fst : X × ℝ → X (∃! h : X → ℝ, ∀ x t, f (x, t) = h x)!
   Conversely, every pullback h ∘ Prod.fst has zero ℝ-derivative everywhere!
2. Locally constant sections along ℝ (degree-0 sheaf sections):
   For ANY type X, α, and function s : X × ℝ → α that is locally constant in
   the ℝ-variable (for each x, IsLocallyConstant (fun t => s (x, t))),
   s factors uniquely through Prod.fst : X × ℝ → X (H⁰(G) = H ⊠ k_ℝ)!
3. Presheaf restriction equivalence along ℝ-intervals (abstract Prop. 5.2.3 core):
   Given a family of types F : Set (X × ℝ) → Type v with restriction maps
   res : ∀ {A B}, B ⊆ A → F A → F B satisfying functoriality (res_refl, res_comp)
   such that every inclusion U ×ˢ I ⊆ U ×ˢ J of nonempty intervals induces a
   bijection on sections (non-characteristic deformation), for ANY open U : Set X
   and ANY two nonempty intervals I, J ⊆ ℝ, F (U ×ˢ I) ≃ F (U ×ˢ J) and
   F (U ×ˢ I) ≃ F (U ×ˢ Set.univ) (so G|_{U × I} is canonically independent of I)!

Not formalized: Kashiwara–Schapira's derived microlocal cut-off lemma
(Prop. 5.2.3) in the full bounded derived category D^b(X × ℝ).

Conventions: Explicit universes u, v; derivatives via HasDerivAt; local
constancy via IsLocallyConstant.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_476256

universe u v

theorem main : (∀ (X : Type u) (f : X × ℝ → ℝ), (∀ x t, HasDerivAt (fun t' => f (x, t')) 0 t) → ∃! h : X → ℝ, ∀ x t, f (x, t) = h x) ∧ (∀ (X : Type u) (h : X → ℝ) (x : X) (t : ℝ), HasDerivAt (fun t' => h (x, t').1) 0 t) ∧ (∀ (X α : Type u) (s : X × ℝ → α), (∀ x, IsLocallyConstant (fun t : ℝ => s (x, t))) → ∃! h : X → α, ∀ x t, s (x, t) = h x) ∧ (∀ (X : Type u) (F : Set (X × ℝ) → Type v) (res : ∀ {A B : Set (X × ℝ)}, B ⊆ A → F A → F B), (∀ (A : Set (X × ℝ)) (x : F A), res Set.Subset.rfl x = x) → (∀ {A B C : Set (X × ℝ)} (h1 : B ⊆ A) (h2 : C ⊆ B) (x : F A), res h2 (res h1 x) = res (h2.trans h1) x) → (∀ (U : Set X) (I : Set ℝ), I.Nonempty → Set.OrdConnected I → Function.Bijective (res (Set.prod_mono_right (Set.subset_univ I) : U ×ˢ I ⊆ U ×ˢ Set.univ))) → ∀ (U : Set X) (I J : Set ℝ), I.Nonempty → Set.OrdConnected I → J.Nonempty → Set.OrdConnected J → Nonempty (F (U ×ˢ I) ≃ F (U ×ˢ Set.univ)) ∧ Nonempty (F (U ×ˢ I) ≃ F (U ×ˢ J))) := by sorry

end OMA.S_mo_476256
