import Mathlib

/-!
# Bicategory of Spans and Cohomological Correspondences (MO 425315)

Source: https://mathoverflow.net/q/425315
Claim lives in Question body:
- Asks for a rigorous construction of a symmetric monoidal 2-category of cohomological
  correspondences:
  - objects are pairs `(X, F)` of a space/scheme `X` and an object `F ∈ D(X)`;
  - 1-morphisms `(X, F) → (Y, G)` are correspondences `(S, f, g, φ)` with `X ←f— S —g→ Y` and
    `φ : f^* F → g^! G`;
  - composition uses the fiber product `S ×_Y S'` with legs `f ∘ p₁`, `g' ∘ p₂` and the composite
    `p₁^* f^* F → p₁^* g^! G → g'^! p₂^* G → ...`.

Conventions mapped to Mathlib:
1. For any category `𝒞 : Type u` with `[Category.{v} 𝒞]` and `[HasPullbacks 𝒞]`:
   - We define `SpanObj X Y` (spans `X ←f— S —g→ Y`), `SpanHom` (morphisms of spans commuting with
     both legs), `spanId X = (X, 𝟙 X, 𝟙 X)`, and `spanComp S S' = (pullback S.g S'.f, ...)`.
   - We prove the bicategory structural isomorphisms: left unitor `spanComp (spanId X) S ≅ S`,
     right unitor `spanComp S (spanId Y) ≅ S`, and associator
     `spanComp (spanComp S S') S'' ≅ spanComp S (spanComp S' S'')` (via universal property of
     pullbacks).
2. For discrete spaces `X : Type u` equipped with `R`-module families `F : X → Type u` (over any
   commutative ring `R : Type u`):
   - We define `CohObj R` (`X`, `F`, module instances), `CohHom A B` (`S`, `f : S → X`, `g : S → Y`,
     `φ : ∀ s, F (f s) →ₗ[R] G (g s)` realizing `f^* F → g^! G`), identity `cohId`, pullback
     composition `cohComp` using the fiber product `{(s, s') : S × S' // g s = f' s'}` and exact
     base-change transport along `g s = f' s'`, and tensor product `cohTensor` (`X × Y`,
     `fun p => F p.1 ⊗[R] G p.2`) with unit `(PUnit, fun _ => R)`.
   - We prove that `cohComp` is unital and associative up to canonical 2-isomorphisms (commuting
     bijections of the underlying correspondences preserving `f`, `g`, and `φ`), and that
     `cohTensor` admits a canonical symmetric braiding 1-isomorphism `(X, F) ⊗ (Y, G) ↔ (Y, G) ⊗ (X, F)`.

What is not stated: the full derived category `D(X; 𝔽_ℓ)` of finite-type `k`-schemes with all
six operations and full coherence diagrams (pentagon/triangle/hexagon) of a symmetric monoidal
`(∞, 2)`-category.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_425315

open CategoryTheory

/-- A span (correspondence) `X ←f— S —g→ Y` in a category `𝒞`. -/
structure SpanObj {𝒞 : Type u} [CategoryTheory.Category.{v} 𝒞] (X Y : 𝒞) where
  S : 𝒞
  f : S ⟶ X
  g : S ⟶ Y

/-- A morphism (2-cell) between spans `X ← S₁ → Y` and `X ← S₂ → Y`. -/
structure SpanHom {𝒞 : Type u} [CategoryTheory.Category.{v} 𝒞] {X Y : 𝒞}
    (S₁ S₂ : SpanObj X Y) where
  α : S₁.S ⟶ S₂.S
  comm_f : α ≫ S₂.f = S₁.f
  comm_g : α ≫ S₂.g = S₁.g

/-- A 2-isomorphism between spans. -/
structure SpanIso {𝒞 : Type u} [CategoryTheory.Category.{v} 𝒞] {X Y : 𝒞}
    (S₁ S₂ : SpanObj X Y) where
  hom : SpanHom S₁ S₂
  inv : SpanHom S₂ S₁
  hom_inv : hom.α ≫ inv.α = CategoryTheory.CategoryStruct.id S₁.S
  inv_hom : inv.α ≫ hom.α = CategoryTheory.CategoryStruct.id S₂.S

/-- Identity span on `X`. -/
def spanId {𝒞 : Type u} [CategoryTheory.Category.{v} 𝒞] (X : 𝒞) : SpanObj X X :=
  ⟨X, CategoryTheory.CategoryStruct.id X, CategoryTheory.CategoryStruct.id X⟩

/-- Composition of spans via pullback. -/
noncomputable def spanComp {𝒞 : Type u} [CategoryTheory.Category.{v} 𝒞]
    [CategoryTheory.Limits.HasPullbacks 𝒞] {X Y Z : 𝒞}
    (S₁ : SpanObj X Y) (S₂ : SpanObj Y Z) : SpanObj X Z :=
  ⟨CategoryTheory.Limits.pullback S₁.g S₂.f,
   CategoryTheory.Limits.pullback.fst S₁.g S₂.f ≫ S₁.f,
   CategoryTheory.Limits.pullback.snd S₁.g S₂.f ≫ S₂.g⟩

/-- An object `(X, F)` of the discrete `R`-linear cohomological correspondence 2-category. -/
structure CohObj (R : Type u) [CommRing R] where
  X : Type u
  F : X → Type u
  addComm : ∀ x, AddCommGroup (F x)
  mod : ∀ x, @Module R (F x) _ (addComm x).toAddCommMonoid

/-- A cohomological correspondence `(S, f, g, φ : f^* F → g^! G)` from `A` to `B`. -/
structure CohHom {R : Type u} [CommRing R] (A B : CohObj R) where
  S : Type u
  f : S → A.X
  g : S → B.X
  φ : ∀ s : S,
    @LinearMap R R _ _ (RingHom.id R) (A.F (f s)) (B.F (g s))
      (A.addComm (f s)).toAddCommMonoid (B.addComm (g s)).toAddCommMonoid
      (A.mod (f s)) (B.mod (g s))

/-- A 2-isomorphism between cohomological correspondences `M₁, M₂ : A → B`. -/
structure Coh2Iso {R : Type u} [CommRing R] {A B : CohObj R} (M₁ M₂ : CohHom A B) where
  e : M₁.S ≃ M₂.S
  comm_f : ∀ s, M₂.f (e s) = M₁.f s
  comm_g : ∀ s, M₂.g (e s) = M₁.g s
  comm_φ : ∀ (s : M₁.S) (a : A.F (M₁.f s)),
    comm_g s ▸ M₂.φ (e s) ((comm_f s).symm ▸ a) = M₁.φ s a

/-- Identity cohomological correspondence on `A`. -/
def cohId {R : Type u} [CommRing R] (A : CohObj R) : CohHom A A where
  S := A.X
  f := id
  g := id
  φ := fun x =>
    letI := A.addComm x
    letI := A.mod x
    @LinearMap.id R (A.F x) _ _ _

/-- Composition of cohomological correspondences via fiber product and base-change transport. -/
def cohComp {R : Type u} [CommRing R] {A B C : CohObj R}
    (M : CohHom A B) (N : CohHom B C) : CohHom A C where
  S := {p : M.S × N.S // M.g p.1 = N.f p.2}
  f := fun p => M.f p.1.1
  g := fun p => N.g p.1.2
  φ := fun p =>
    letI := A.addComm (M.f p.1.1)
    letI := A.mod (M.f p.1.1)
    letI := B.addComm (M.g p.1.1)
    letI := B.mod (M.g p.1.1)
    letI := B.addComm (N.f p.1.2)
    letI := B.mod (N.f p.1.2)
    letI := C.addComm (N.g p.1.2)
    letI := C.mod (N.g p.1.2)
    { toFun := fun a => N.φ p.1.2 (p.2 ▸ M.φ p.1.1 a)
      map_add' := fun a₁ a₂ => by
        have h1 : (M.φ p.1.1) (a₁ + a₂) = (M.φ p.1.1) a₁ + (M.φ p.1.1) a₂ := (M.φ p.1.1).map_add' a₁ a₂
        rw [h1]
        have htr : ∀ (y₁ y₂ : B.X) (hy : y₁ = y₂) (u v : B.F y₁),
            hy ▸ (@HAdd.hAdd _ _ _ (@instHAdd _ (B.addComm y₁).toAdd) u v) =
              @HAdd.hAdd _ _ _ (@instHAdd _ (B.addComm y₂).toAdd) (hy ▸ u) (hy ▸ v) := by
          rintro _ _ rfl _ _; rfl
        rw [htr _ _ p.2]
        exact (N.φ p.1.2).map_add' _ _
      map_smul' := fun r a => by
        have h1 : (M.φ p.1.1) (r • a) = r • (M.φ p.1.1) a := (M.φ p.1.1).map_smul' r a
        rw [h1]
        have htr : ∀ (y₁ y₂ : B.X) (hy : y₁ = y₂) (u : B.F y₁),
            hy ▸ (@HSMul.hSMul _ _ _ (@instHSMul _ _ (B.mod y₁).toSMul) r u) =
              @HSMul.hSMul _ _ _ (@instHSMul _ _ (B.mod y₂).toSMul) r (hy ▸ u) := by
          rintro _ _ rfl _; rfl
        rw [htr _ _ p.2]
        exact (N.φ p.1.2).map_smul' r _ }

/-- Tensor product of objects `(X, F) ⊗ (Y, G) = (X × Y, F ⊗_R G)`. -/
def cohTensorObj {R : Type u} [CommRing R] (A B : CohObj R) : CohObj R where
  X := A.X × B.X
  F := fun p =>
    letI := A.addComm p.1; letI := A.mod p.1
    letI := B.addComm p.2; letI := B.mod p.2
    TensorProduct R (A.F p.1) (B.F p.2)
  addComm := fun p =>
    letI := A.addComm p.1; letI := A.mod p.1
    letI := B.addComm p.2; letI := B.mod p.2
    inferInstance
  mod := fun p =>
    letI := A.addComm p.1; letI := A.mod p.1
    letI := B.addComm p.2; letI := B.mod p.2
    inferInstance

/-- Unitor and associator 2-isomorphisms for spans in any category with pullbacks, plus unitality,
associativity, and symmetric braiding for `R`-linear cohomological correspondences. -/
theorem main : (∀ (𝒞 : Type u) [CategoryTheory.Category.{v} 𝒞] [CategoryTheory.Limits.HasPullbacks 𝒞], (∀ (X Y : 𝒞) (S : SpanObj X Y), Nonempty (SpanIso (spanComp (spanId X) S) S) ∧ Nonempty (SpanIso (spanComp S (spanId Y)) S)) ∧ (∀ (X Y Z W : 𝒞) (S₁ : SpanObj X Y) (S₂ : SpanObj Y Z) (S₃ : SpanObj Z W), Nonempty (SpanIso (spanComp (spanComp S₁ S₂) S₃) (spanComp S₁ (spanComp S₂ S₃))))) ∧ (∀ (R : Type u) [CommRing R], (∀ (A B : CohObj R) (M : CohHom A B), Nonempty (Coh2Iso (cohComp (cohId A) M) M) ∧ Nonempty (Coh2Iso (cohComp M (cohId B)) M)) ∧ (∀ (A B C D : CohObj R) (M₁ : CohHom A B) (M₂ : CohHom B C) (M₃ : CohHom C D), Nonempty (Coh2Iso (cohComp (cohComp M₁ M₂) M₃) (cohComp M₁ (cohComp M₂ M₃)))) ∧ (∀ (A B : CohObj R), ∃ (σ : (cohTensorObj A B).X ≃ (cohTensorObj B A).X), ∀ p : (cohTensorObj A B).X, letI := (cohTensorObj A B).addComm p; letI := (cohTensorObj A B).mod p; letI := (cohTensorObj B A).addComm (σ p); letI := (cohTensorObj B A).mod (σ p); Nonempty ((cohTensorObj A B).F p ≃ₗ[R] (cohTensorObj B A).F (σ p)))) := by sorry

end OMA.S_mo_425315
