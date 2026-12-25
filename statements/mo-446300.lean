import Mathlib

/-!
# Comodule Cofixed Points, Amitsur Descent Equalizer, and Endomorphisms of Fiber Functors (MO 446300)

Source: https://mathoverflow.net/q/446300
Claims live in Question body:
- Question recalls two perspectives on the Steenrod algebra and motivic Galois group:
  1. Endomorphisms `End(ω)` of a fiber functor `ω : 𝒞 ⥤ 𝒟` form a monoid acting naturally on
     every `ω.obj X`.
  2. Descent along `R → A` via the Amitsur complex `M —ι→ A ⊗_R M —d₀,d₁⇉ (A ⊗_R A) ⊗_R M` and
     cofixed points (equalizer of a comodule coaction with the trivial coaction).

Conventions mapped to Mathlib:
- Given a commutative ring `R : Type u`:
  1. **Comodule cofixed points**: for any `R`-modules `M, N, C : Type v`, grouplike element
     `g : C`, and coactions `ρM : M →ₗ[R] TensorProduct R M C`, `ρN : N →ₗ[R] TensorProduct R N C`,
     the cofixed points `cofix ρM g := {m : M | ρM m = m ⊗ₜ[R] g}` form an `R`-submodule of `M`
     (the equalizer of `ρM` and `m ↦ m ⊗ₜ[R] g`), and any comodule map `f : M →ₗ[R] N` restricts
     to a linear map `cofix ρM g →ₗ[R] cofix ρN g`.
  2. **Split Amitsur descent equalizer**: for any `R`-algebra `A : Type v` admitting an `R`-linear
     splitting `ε : A →ₗ[R] R` with `ε 1 = 1` and any `R`-module `M : Type v`, define
     `ι m := 1 ⊗ₜ[R] m`, `d₀ (a ⊗ₜ m) := (a ⊗ₜ 1) ⊗ₜ m`, `d₁ (a ⊗ₜ m) := (1 ⊗ₜ a) ⊗ₜ m`. Then
     `d₀ ∘ ι = d₁ ∘ ι`, `ι` is injective, and `∀ x, d₀ x = d₁ x ↔ ∃! m : M, ι m = x`!
  3. **Endomorphisms of a fiber functor**: in any categories `𝒞 : Type u`, `𝒟 : Type v`
     (`[Category.{w} 𝒞]`, `[Category.{w} 𝒟]`) and functor `ω : 𝒞 ⥤ 𝒟`, `ω ⟶ ω` forms a `Monoid`
     under vertical composition acting naturally on `ω.obj X`.

What is not stated: the motivic Steenrod algebra, spectra `Mod_𝕊 → Mod_{H𝔽_p}`, the Adams spectral
sequence, or faithfully flat descent without a linear splitting.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_446300

open CategoryTheory

/-- Submodule of cofixed points `{m ∈ M | ρ m = m ⊗ₜ g}` of a coaction relative to `g ∈ C`. -/
def cofixSub {R : Type u} [CommRing R] {M C : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup C] [Module R C]
    (ρ : M →ₗ[R] TensorProduct R M C) (g : C) : Submodule R M where
  carrier := {m | ρ m = TensorProduct.tmul R m g}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ρ (x + y) = TensorProduct.tmul R (x + y) g
    rw [map_add, hx, hy, TensorProduct.add_tmul]
  smul_mem' r {x} hx := by
    change ρ (r • x) = TensorProduct.tmul R (r • x) g
    rw [map_smul, hx, TensorProduct.smul_tmul']

/-- Amitsur inclusion `ι : M →ₗ[R] A ⊗[R] M` sending `m ↦ 1 ⊗ₜ m`. -/
def amitsurInc {R : Type u} [CommRing R] (A M : Type v)
    [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] :
    M →ₗ[R] TensorProduct R A M where
  toFun m := TensorProduct.tmul R (1 : A) m
  map_add' x y := TensorProduct.tmul_add _ x y
  map_smul' r x := TensorProduct.tmul_smul r (1 : A) x

/-- First Amitsur coface `d₀ : A ⊗ M → (A ⊗ A) ⊗ M` sending `a ⊗ m ↦ (a ⊗ 1) ⊗ m`. -/
def amitsurD0 {R : Type u} [CommRing R] (A M : Type v)
    [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] :
    TensorProduct R A M →ₗ[R] TensorProduct R (TensorProduct R A A) M :=
  LinearMap.rTensor M
    { toFun := fun a => TensorProduct.tmul R a (1 : A)
      map_add' := fun x y => TensorProduct.add_tmul x y _
      map_smul' := fun r x => TensorProduct.smul_tmul' r x _ }

/-- Second Amitsur coface `d₁ : A ⊗ M → (A ⊗ A) ⊗ M` sending `a ⊗ m ↦ (1 ⊗ a) ⊗ m`. -/
def amitsurD1 {R : Type u} [CommRing R] (A M : Type v)
    [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] :
    TensorProduct R A M →ₗ[R] TensorProduct R (TensorProduct R A A) M :=
  LinearMap.rTensor M
    { toFun := fun a => TensorProduct.tmul R (1 : A) a
      map_add' := fun x y => TensorProduct.tmul_add _ x y
      map_smul' := fun r x => TensorProduct.tmul_smul r _ x }

/-- Functoriality of comodule cofixed points, exactness of the split Amitsur descent equalizer,
and natural monoid action of `End(ω)` for any functor `ω : 𝒞 ⥤ 𝒟`. -/
theorem main : (∀ (R : Type u) [CommRing R] (M N C : Type v) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup C] [Module R C] (ρM : M →ₗ[R] TensorProduct R M C) (ρN : N →ₗ[R] TensorProduct R N C) (g : C) (f : M →ₗ[R] N), (∀ m, (LinearMap.rTensor C f) (ρM m) = ρN (f m)) → ∀ m ∈ cofixSub ρM g, f m ∈ cofixSub ρN g) ∧ (∀ (R : Type u) [CommRing R] (A M : Type v) [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] (ε : A →ₗ[R] R), ε 1 = 1 → (amitsurD0 (R := R) A M).comp (amitsurInc (R := R) A M) = (amitsurD1 (R := R) A M).comp (amitsurInc (R := R) A M) ∧ Function.Injective (amitsurInc (R := R) A M) ∧ ∀ x : TensorProduct R A M, amitsurD0 (R := R) A M x = amitsurD1 (R := R) A M x ↔ ∃! m : M, amitsurInc (R := R) A M m = x) ∧ (∀ (𝒞 : Type u) [Category.{w} 𝒞] (𝒟 : Type v) [Category.{w} 𝒟] (ω : 𝒞 ⥤ 𝒟) (α β : ω ⟶ ω) {X Y : 𝒞} (f : X ⟶ Y), (𝟙 ω : ω ⟶ ω) ≫ α = α ∧ α ≫ 𝟙 ω = α ∧ (α ≫ β).app X = α.app X ≫ β.app X ∧ α.app X ≫ ω.map f = ω.map f ≫ α.app Y) := by sorry

end OMA.S_mo_446300
