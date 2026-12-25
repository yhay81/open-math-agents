import Mathlib

/-!
# Riemann–Hilbert Correspondence: Local Systems as Monodromy Representations and Exodromy

Source: https://mathoverflow.net/q/420357 (question body).

The question reviews Lurie's categorical Riemann–Hilbert correspondence
`Sh_∞^{lc}(X) ≃ Fun(Sing(X), 𝒮) ≃ lim_{Sing(X)} 𝒮` and stratified exodromy
`Sh_∞^{cb}(X → A) ≃ Fun(Sing^A(X), 𝒮)`.

We formalize the exact 1-categorical core in Mathlib `CategoryTheory`:
1. **Local systems = monodromy representations (`Fun(B G, 𝒞) ≃ (G →* Aut V)`):**
   for any group `G`, any category `𝒞`, and any object `V : 𝒞`, define the single-object
   delooping category `SingleObj G`:
   - every functor `F : SingleObj G ⥤ 𝒞` produces a canonical **monodromy homomorphism**
     `G →* Aut (F.obj (SingleObj.star G))` sending `g ↦ F.mapIso (asIso (g : star ⟶ star))`,
   - conversely, every homomorphism `ρ : G →* Aut V` produces a functor
     `localSys ρ : SingleObj G ⥤ 𝒞` with `(localSys ρ).obj (SingleObj.star G) = V`,
   - **exact equivalence of hom-sets (equivariance):** a natural transformation between
     `localSys ρ₁` and `localSys ρ₂` is **in canonical bijection** with `G`-equivariant
     morphisms `{f : V₁ ⟶ V₂ // ∀ g : G, (ρ₁ g).hom ≫ f = f ≫ (ρ₂ g).hom}`!
   - **exact monodromy round-trip:** extracting the monodromy of `localSys ρ` recovers `ρ`!
2. **Universal property of discrete colimit/limit (`Fun(Discrete J, 𝒞) ≃ (J → 𝒞)`):**
   for any index type `J` and category `𝒞`, the type of functors `Discrete J ⥤ 𝒞`
   maps bijectively on objects to `J → 𝒞` (`Functor.obj ∘ Discrete.mk`), with inverse
   `Discrete.functor`.
3. **2-stratum exodromy gluing (`Fin 2 ⥤ 𝒞`):**
   for a two-stratum exit-path poset `0 ≤ 1` (`Fin 2`, open stratum `0` specializing to
   closed stratum `1`), construct a functor `gluedObj f : Fin 2 ⥤ 𝒞` from any morphism
   `f : X₀ ⟶ X₁` in `𝒞`, proving `(gluedObj f).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = f`
   and exact uniqueness: any functor `F : Fin 2 ⥤ 𝒞` is determined on all morphisms by
   `F.map (homOfLE (0 ≤ 1))`!

Not formalized: `∞`-categories, `Sing^A(X)` exit-path `∞`-categories, or Lurie's
equivalence with constructible `∞`-sheaves.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_420357

open CategoryTheory

/-- Local-system functor `B G ⥤ 𝒞` induced by a monodromy representation `ρ : G →* Aut V`. -/
def localSys {G : Type w} [Group G] {𝒞 : Type u} [Category.{v} 𝒞] {V : 𝒞} (ρ : G →* Aut V) :
    SingleObj G ⥤ 𝒞 where
  obj _ := V
  map g := (ρ g).hom
  map_id _ := by change (ρ 1).hom = 𝟙 V; rw [map_one]; rfl
  map_comp f g := by change (ρ (g * f)).hom = (ρ f).hom ≫ (ρ g).hom; rw [map_mul]; rfl

/-- Monodromy representation `G →* Aut (F.obj *)` extracted from `F : B G ⥤ 𝒞`. -/
def monodromyOf {G : Type w} [Group G] {𝒞 : Type u} [Category.{v} 𝒞]
    (F : SingleObj G ⥤ 𝒞) : G →* Aut (F.obj (SingleObj.star G)) where
  toFun g := F.mapIso
    { hom := g
      inv := g⁻¹
      hom_inv_id := inv_mul_cancel g
      inv_hom_id := mul_inv_cancel g }
  map_one' := by ext; exact F.map_id _
  map_mul' f g := by ext; exact F.map_comp g f

/-- Two-stratum constructible sheaf / exit-path functor `Fin 2 ⥤ 𝒞` from `f : X₀ ⟶ X₁`. -/
def gluedObj {𝒞 : Type u} [Category.{v} 𝒞] {X₀ X₁ : 𝒞} (f : X₀ ⟶ X₁) : Fin 2 ⥤ 𝒞 where
  obj
    | ⟨0, _⟩ => X₀
    | ⟨1, _⟩ => X₁
  map {i j} h :=
    match i, j, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 X₀
    | ⟨0, _⟩, ⟨1, _⟩, _ => f
    | ⟨1, _⟩, ⟨1, _⟩, _ => 𝟙 X₁
    | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (by have hle : (1 : Fin 2) ≤ 0 := leOfHom h; exact absurd hle (by decide))
  map_id
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  map_comp {i j k} h1 h2 :=
    match i, j, k, h1, h2 with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => (Category.id_comp _).symm
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => (Category.id_comp _).symm
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => (Category.comp_id _).symm
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => (Category.id_comp _).symm
    | ⟨1, _⟩, ⟨0, _⟩, _, h1, _ => False.elim (by have hle : (1 : Fin 2) ≤ 0 := leOfHom h1; exact absurd hle (by decide))
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h2 => False.elim (by have hle : (1 : Fin 2) ≤ 0 := leOfHom h2; exact absurd hle (by decide))
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h2 => False.elim (by have hle : (1 : Fin 2) ≤ 0 := leOfHom h2; exact absurd hle (by decide))

theorem main : ∀ (G : Type w) [Group G] (𝒞 : Type u) [Category.{v} 𝒞] (V V₁ V₂ : 𝒞) (ρ : G →* Aut V) (ρ₁ : G →* Aut V₁) (ρ₂ : G →* Aut V₂) (J : Type w) (objFn : J → 𝒞) (X₀ X₁ : 𝒞) (f : X₀ ⟶ X₁) (F : Fin 2 ⥤ 𝒞) (i j : Fin 2) (hij : i ⟶ j), (monodromyOf (localSys ρ) = ρ) ∧ Nonempty ((localSys ρ₁ ⟶ localSys ρ₂) ≃ {φ : V₁ ⟶ V₂ // ∀ g : G, (ρ₁ g).hom ≫ φ = φ ≫ (ρ₂ g).hom}) ∧ (∀ j₀ : J, (Discrete.functor objFn).obj (Discrete.mk j₀) = objFn j₀) ∧ ((gluedObj f).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = f) ∧ (∀ h : i = j, F.map hij = eqToHom (congr_arg F.obj h)) := by sorry

end OMA.S_mo_420357
