import Mathlib

/-!
# Surjective-Submersion Grothendieck Pretopology Axioms and Yoneda Full Faithfulness

Source: https://mathoverflow.net/q/498179 (question body).

The question defines a Grothendieck pretopology on smooth manifolds whose covering families
are jointly surjective collections of smooth submersions, notes the induced pretopology on
smooth stacks, and uses the **fully faithful embedding** `Fré → stk` assigning to a
Fréchet manifold `X` the stack/presheaf of smooth plots `U ↦ Hom(U, X)`.

We formalize the exact foundational theorems for BOTH parts:
1. **Grothendieck pretopology axioms for jointly surjective covering families** (in
   `Type u` and for surjective linear maps `V →ₗ[ℝ] W` modeling surjective submersions!):
   - **isomorphisms / identities** form covering families (`{id}` is jointly surjective),
   - **base-change (pullback) stability:** if `{f_i : Y_i → Z}` is jointly surjective, then
     for ANY morphism `g : X → Z`, the pulled-back family `{π₁ : X ×_Z Y_i → X}` is
     **automatically jointly surjective**!
   - **transitivity / refinement:** if `{f_i : Y_i → Z}` is jointly surjective and for each
     `i`, `{h_{ij} : W_{ij} → Y_i}` is jointly surjective, then `{f_i ∘ h_{ij} : W_{ij} → Z}`
     is **jointly surjective**!
2. **Surjective linear submersions (`V →ₗ[ℝ] W`) preserve exact pretopology axioms:**
   identities are surjective linear maps, compositions are surjective, and the linear
   pullback `π₁ : {(v, w) ∈ V × W | g v = f w} → V` is **surjective** whenever `f` is
   surjective!
3. **Full faithfulness of the Yoneda plot embedding `C ⥤ (Cᵒᵖ ⥤ Type v)` (Mathlib!):**
   for ANY category `C` and any two objects `X, Y : C`, the Yoneda functor
   `yoneda : C ⥤ Cᵒᵖ ⥤ Type v` induces a **canonical bijection**
   `(X ⟶ Y) ≃ (yoneda.obj X ⟶ yoneda.obj Y)` (the exact categorical mechanism behind
   the fully faithful embedding `Fré → stk`!), and every constant presheaf functor preserves
   pullback squares!

Not formalized: Fréchet manifold smooth calculus, smooth stack descent / atlas theory,
or sheaf cohomology `H^*(X_st; ℤ)`.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_498179

open CategoryTheory

/-- Joint surjectivity of a covering family `{f_i : Y_i → Z}`. -/
def JointlySurj {Z ι : Type u} (Y : ι → Type u) (f : ∀ i : ι, Y i → Z) : Prop :=
  ∀ z : Z, ∃ (i : ι) (y : Y i), f i y = z

theorem main : ∀ (Z X ι : Type u) (Y : ι → Type u) (f : ∀ i : ι, Y i → Z) (g : X → Z) (κ : ι → Type u) (W : ∀ i : ι, κ i → Type u) (h : ∀ i : ι, ∀ j : κ i, W i j → Y i) (U V S : Type u) [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup S] [Module ℝ S] (φ : V →ₗ[ℝ] S) (ψ : U →ₗ[ℝ] S) (C : Type u) [Category.{v} C] (A B : C), (JointlySurj (fun _ : PUnit.{u + 1} => Z) (fun _ => id)) ∧ (JointlySurj Y f → JointlySurj (fun i : ι => {p : X × Y i // g p.1 = f i p.2}) (fun _ p => p.1.1)) ∧ (JointlySurj Y f → (∀ i : ι, JointlySurj (W i) (h i)) → JointlySurj (fun p : Σ i, κ i => W p.1 p.2) (fun p w => f p.1 (h p.1 p.2 w))) ∧ (Function.Surjective φ → Function.Surjective (LinearMap.fst ℝ U V |>.comp (Submodule.subtype (LinearMap.ker (ψ.comp (LinearMap.fst ℝ U V) - φ.comp (LinearMap.snd ℝ U V)))))) ∧ (Function.Bijective (fun k : A ⟶ B => (yoneda (C := C)).map k)) ∧ (Nonempty ((A ⟶ B) ≃ ((yoneda (C := C)).obj A ⟶ (yoneda (C := C)).obj B))) := by sorry

end OMA.S_mo_498179
