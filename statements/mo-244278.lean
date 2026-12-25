import Mathlib

/-!
# Compatibility of Fulton, Rost–Gersten, and Motivic Homotopy Pullbacks (MO 244278)

Source: https://mathoverflow.net/q/244278
Claims live in Question body:
- Question considers a morphism `f : X → Y` of smooth projective `k`-schemes and three pullbacks
  on Chow / cohomology groups: Fulton's pullback `f^*_{Ful}`, Rost's pullback `f^*_R` induced on
  cohomology `H^p(C^*(•, K^M_p))` by a cochain map, and the motivic homotopy pullback
  `f^*_{Ho}(α) = α ∘ Σ^∞_{T,+}(f)` under `BQ : CH^p ≃ H^p` and `Rep_M : CH^p ≃ Hom(Σ^∞_{T,+}, Mℤ[2p, p])`,
  asking whether they are compatible and functorial.

Conventions mapped to Mathlib:
- **Rost cochain pullback on cohomology**: given a commutative ring `R : Type u` and cochain
  complexes `(C, dC)` indexed by `ℤ` (`d² = 0`), a cochain map `φ : ∀ i, CY i →ₗ[R] CX i`
  (`∀ i, (dX i).comp (φ i) = (φ (i + 1)).comp (dY i)`) maps `ker (dY p)` into `ker (dX p)`,
  maps `cohomSub CY dY p` into `cohomSub CX dX p`, descends to an `R`-linear map
  `cohomMap : H^p(CY) →ₗ[R] H^p(CX)`, and satisfies strict functoriality (`cohomMap id = id`,
  `cohomMap (ψ ∘ φ) = cohomMap ψ ∘ cohomMap φ`).
- **Compatibility triangle via `BQ` and `Rep_M`**: given `R`-linear equivalences
  `BQ_X, BQ_Y, Rep_X, Rep_Y`, if `BQ` intertwines `f^*_{Ful}` and `f^*_R` and `Rep` intertwines
  `f^*_{Ful}` and `f^*_{Ho}`, then the composite isomorphism `Rep ∘ BQ⁻¹` intertwines `f^*_R`
  and `f^*_{Ho}`, and compatibility is preserved under composition `g ∘ f` (using contravariant
  Yoneda pullback `α ↦ F.map f ≫ α` in any category `𝒞`).
- **Adjointness of cycle pullback and linear-functional pullback**: for any map `f : X → Y` between
  finite cycle sets, linear pushforward `f_* : (X →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ)` (`Finsupp.lmapDomain ℤ ℤ f`)
  and Yoneda pullback `f^* : (Y → ℤ) →ₗ[ℤ] (X → ℤ)` (`α ↦ α ∘ f`) satisfy the exact projection
  identity `∑ x, f^* α x * c x = ∑ y, α y * f_* c y`.

What is not stated: the Bloch–Quillen–Kerz isomorphism for Milnor `K`-theory sheaves, the Gersten
resolution, or Voevodsky's stable motivic homotopy category `SH(k)`.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_244278

open CategoryTheory

/-- Transport helper along `j + 1 = i` for defining `H^i`. -/
def prevDiffAux {R : Type u} [CommRing R] (C : ℤ → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] {j i : ℤ} (h : j + 1 = i)
    (f : C j →ₗ[R] C (j + 1)) : C j →ₗ[R] C i :=
  by subst h; exact f

/-- Previous differential `C (i - 1) →ₗ[R] C i` transported along `i - 1 + 1 = i`. -/
def prevDiff {R : Type u} [CommRing R] (C : ℤ → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (d : ∀ i : ℤ, C i →ₗ[R] C (i + 1)) (i : ℤ) : C (i - 1) →ₗ[R] C i :=
  prevDiffAux C (sub_add_cancel i 1) (d (i - 1))

/-- Coboundary submodule `im (prevDiff i) ∩ ker (d i)` inside `ker (d i)`. -/
def cohomSub {R : Type u} [CommRing R] (C : ℤ → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (d : ∀ i : ℤ, C i →ₗ[R] C (i + 1)) (i : ℤ) : Submodule R (LinearMap.ker (d i)) :=
  (LinearMap.range (prevDiff C d i)).comap (LinearMap.ker (d i)).subtype

/-- Cohomology module `H^i(C) = ker (d i) ⧸ cohomSub C d i`. -/
abbrev Cohom {R : Type u} [CommRing R] (C : ℤ → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (d : ∀ i : ℤ, C i →ₗ[R] C (i + 1)) (i : ℤ) : Type v :=
  LinearMap.ker (d i) ⧸ cohomSub C d i

/-- Functoriality of cochain-induced cohomology pullback `H^p(φ)`, compatibility of `f^*_{Ful}`,
`f^*_R`, and `f^*_{Ho}` across `BQ` and `Rep_M` (including composition via Yoneda pullback), and
the adjoint pairing identity between `Finsupp.lmapDomain` pushforward and pullback `α ↦ α ∘ f`. -/
theorem main : (∀ (R : Type u) [CommRing R] (CX CY CZ : ℤ → Type v) [∀ i, AddCommGroup (CX i)] [∀ i, Module R (CX i)] [∀ i, AddCommGroup (CY i)] [∀ i, Module R (CY i)] [∀ i, AddCommGroup (CZ i)] [∀ i, Module R (CZ i)] (dX : ∀ i, CX i →ₗ[R] CX (i + 1)) (dY : ∀ i, CY i →ₗ[R] CY (i + 1)) (dZ : ∀ i, CZ i →ₗ[R] CZ (i + 1)) (p : ℤ), ∃ (Hmap : ∀ {CA CB : ℤ → Type v} [∀ i, AddCommGroup (CA i)] [∀ i, Module R (CA i)] [∀ i, AddCommGroup (CB i)] [∀ i, Module R (CB i)] (dA : ∀ i, CA i →ₗ[R] CA (i + 1)) (dB : ∀ i, CB i →ₗ[R] CB (i + 1)) (φ : ∀ i, CA i →ₗ[R] CB i), (∀ i, (dB i).comp (φ i) = (φ (i + 1)).comp (dA i)) → Cohom CA dA p →ₗ[R] Cohom CB dB p), (∀ (φ : ∀ i, CZ i →ₗ[R] CY i) (ψ : ∀ i, CY i →ₗ[R] CX i) (hφ : ∀ i, (dY i).comp (φ i) = (φ (i + 1)).comp (dZ i)) (hψ : ∀ i, (dX i).comp (ψ i) = (ψ (i + 1)).comp (dY i)), (Hmap dY dX ψ hψ).comp (Hmap dZ dY φ hφ) = Hmap dZ dX (fun i => (ψ i).comp (φ i)) (fun i => by rw [← LinearMap.comp_assoc, hψ i, LinearMap.comp_assoc, hφ i, LinearMap.comp_assoc])) ∧ (Hmap dX dX (fun _ => LinearMap.id) (fun _ => by simp) = LinearMap.id)) ∧ (∀ (R : Type u) [CommRing R] (CHX CHY HX HY SHX SHY : Type v) [AddCommGroup CHX] [Module R CHX] [AddCommGroup CHY] [Module R CHY] [AddCommGroup HX] [Module R HX] [AddCommGroup HY] [Module R HY] [AddCommGroup SHX] [Module R SHX] [AddCommGroup SHY] [Module R SHY] (bqX : CHX ≃ₗ[R] HX) (bqY : CHY ≃ₗ[R] HY) (repX : CHX ≃ₗ[R] SHX) (repY : CHY ≃ₗ[R] SHY) (fFul : CHY →ₗ[R] CHX) (fR : HY →ₗ[R] HX) (fHo : SHY →ₗ[R] SHX), (∀ c, bqX (fFul c) = fR (bqY c)) → (∀ c, repX (fFul c) = fHo (repY c)) → ∀ h : HY, (repX.toLinearMap.comp bqX.symm.toLinearMap) (fR h) = fHo ((repY.toLinearMap.comp bqY.symm.toLinearMap) h)) ∧ (∀ (𝒞 𝒟 : Type u) [Category.{w} 𝒞] [Category.{w} 𝒟] (F : 𝒞 ⥤ 𝒟) (T : 𝒟) {X Y Z : 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z) (α : F.obj Z ⟶ T), F.map (f ≫ g) ≫ α = F.map f ≫ (F.map g ≫ α)) ∧ (∀ (X Y : Type u) [Fintype X] [Fintype Y] (f : X → Y) (α : Y → ℤ) (c : X →₀ ℤ), ∑ x : X, α (f x) * c x = ∑ y : Y, α y * (Finsupp.lmapDomain ℤ ℤ f c) y) := by sorry

end OMA.S_mo_244278