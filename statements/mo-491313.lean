import Mathlib

/-!
# Continuity of Postcomposition and Section Functor Properties in Eliasson's Model

Source: https://mathoverflow.net/questions/491313

MathOverflow question 491313 recalls Eliasson's 1967 manifold model: a section
functor `F : Vect(M) -> Ban` over a closed manifold `M` satisfies three axioms:
1. `F(E)` embeds into continuous sections `C^0(M, E)`;
2. every vector bundle morphism `T : E -> F` induces a bounded linear operator
   `T_* : F(E) -> F(F)`;
3. for any open subset `O ⊂ E` projecting onto `M` and any fiber-preserving
   map `f : O -> F` of class `C^r`, the set `F(O) = { ξ ∈ F(E) | ∀ x, (x, ξ x) ∈ O }`
   maps into `F(F)` under postcomposition `ξ ↦ (x ↦ f(x, ξ x))`, and
   `f_* : F(O) -> F(F)` is continuous.

This statement formalizes the exact `C^0` (trivial-bundle) realization of all
three axioms over any compact topological space `M` (in particular any closed
manifold `M`) and normed spaces `E, F` over `ℝ` (with `F` a Banach space when
complete):
1. **Banach space structure and bounded linear functoriality:** `C(M, E)` carries
   the supremum norm (`CompleteSpace C(M, E)` whenever `CompleteSpace E`); every
   continuous family of bounded linear maps `T : C(M, E →L[ℝ] F)` induces a
   bounded linear map `T_* : C(M, E) →L[ℝ] C(M, F)` given by `(T_* ξ) x = T x (ξ x)`
   with operator norm `‖T_*‖ ≤ ‖T‖`, satisfying functoriality `(id)_* = id` and
   `(S ∘ T)_* = S_* ∘ T_*`.
2. **Openness of `F(O)`:** For any open subset `O ⊆ M × E`, the set of sections
   `U(O) = { ξ : C(M, E) | ∀ x : M, (x, ξ x) ∈ O }` is open in `C(M, E)` (using
   compactness of `M`).
3. **Continuity of postcomposition `f_*`:** For any open subset `O ⊆ M × E` and
   any continuous fiber-preserving map `f : O → F`, the induced postcomposition
   map `f_* : U(O) → C(M, F)` sending `ξ ↦ (x ↦ f ⟨(x, ξ x), _⟩)` is well-defined
   and continuous in the supremum-norm topology (hence also for every `C^r` map
   `f`).

What is not stated: general nontrivial smooth vector bundles over manifolds,
Sobolev/Hölder section functors `H^s`/`C^{k, α}`, or the Banach manifold atlas
structure on `F(N)` for a smooth target manifold `N`.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_491313

/-- The set of continuous sections taking values in an open subset `O ⊆ M × E`. -/
def openSections {M : Type u} {E : Type v} [TopologicalSpace M] [TopologicalSpace E]
    (O : Set (M × E)) : Set C(M, E) :=
  { ξ : C(M, E) | ∀ x : M, (x, ξ x) ∈ O }

/-- Postcomposition of a continuous section in `openSections O` with `f : O → F`. -/
def postcomp {M : Type u} {E : Type v} {F : Type w}
    [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace F]
    {O : Set (M × E)} (f : C(O, F)) (ξ : openSections O) : C(M, F) :=
  ⟨fun x => f ⟨(x, ξ.1 x), ξ.2 x⟩,
    f.continuous.comp ((continuous_id.prodMk ξ.1.continuous).subtype_mk ξ.2)⟩

theorem main : (∀ (M : Type u) [TopologicalSpace M] [CompactSpace M] (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E], CompleteSpace C(M, E)) ∧ (∀ (M : Type u) [TopologicalSpace M] [CompactSpace M] (E : Type v) (F : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : C(M, E →L[ℝ] F)), ∃ (L : C(M, E) →L[ℝ] C(M, F)), (∀ ξ x, L ξ x = T x (ξ x)) ∧ ‖L‖ ≤ ‖T‖) ∧ (∀ (M : Type u) [TopologicalSpace M] [CompactSpace M] (E : Type v) (F : Type w) (G : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (T : C(M, E →L[ℝ] F)) (S : C(M, F →L[ℝ] G)) (L₁ : C(M, E) →L[ℝ] C(M, F)) (L₂ : C(M, F) →L[ℝ] C(M, G)) (L₁₂ : C(M, E) →L[ℝ] C(M, G)) (Lid : C(M, E) →L[ℝ] C(M, E)), (∀ ξ x, L₁ ξ x = T x (ξ x)) → (∀ η x, L₂ η x = S x (η x)) → (∀ ξ x, L₁₂ ξ x = S x (T x (ξ x))) → (∀ ξ x, Lid ξ x = ξ x) → L₁₂ = L₂.comp L₁ ∧ Lid = ContinuousLinearMap.id ℝ C(M, E)) ∧ (∀ (M : Type u) [TopologicalSpace M] [CompactSpace M] (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (M × E)), IsOpen O → IsOpen (openSections O)) ∧ (∀ (M : Type u) [TopologicalSpace M] [CompactSpace M] (E : Type v) (F : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (O : Set (M × E)), IsOpen O → ∀ (f : C(O, F)), Continuous (postcomp f)) := by sorry

end OMA.S_mo_491313
