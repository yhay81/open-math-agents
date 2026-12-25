import Mathlib

/-!
# Symmetric Monoidal Tensor Product of `k`-Linear dg-Categories

Source: https://mathoverflow.net/questions/385520

MathOverflow question 385520 recalls the symmetric monoidal tensor product
`C ⊗_{dgCat_k} D` on the category `dgCat_k` of `k`-linear differential graded
categories over a commutative ring `k`:
- `Obj(C ⊗ D) := Obj(C) × Obj(D)`,
- `(C ⊗ D)((X, Y), (X', Y'))_* := C(X, X')_* ⊗_k D(Y, Y')_*`,
with the Koszul sign rule for composition, the graded Leibniz rule for the
differential, and the Koszul symmetric braiding `C ⊗ D → D ⊗ C`.

This statement formalizes this exact construction for any commutative ring `k`
and arbitrary `ℤ`-graded `k`-linear dg-categories `C, D` (using `ModuleCat.{u} k`
for degree-wise hom-modules):
1. `tensorObj (C D)` has objects `C.Obj × D.Obj` and degree-`n` morphism module
   `TenHom C D X X' Y Y' n := ⨁_{p : ℤ} (C(X, X')_p ⊗_k D(Y, Y')_{n - p})`.
2. Explicit Koszul differential `tenD (f ⊗ g) = df ⊗ g + (-1)^p (f ⊗ dg)`,
   explicit Koszul composition
   `tenComp (f' ⊗ g') (f ⊗ g) = (-1)^{|g'|·|f|} (f' ∘ f) ⊗ (g' ∘ g)`,
   and identity `id_X ⊗ id_Y` satisfy `d² = 0`, `d(id) = 0`, `id_comp`, `comp_id`,
   `assoc`, and the graded Leibniz rule `d(u ∘ v) = du ∘ v + (-1)^{|u|} u ∘ dv`.
3. The explicit Koszul swap map `tenSwap (f ⊗ g) = (-1)^{p(n-p)} (g ⊗ f)` defines
   an involutive strict dg-functor `tensorDGCat C D → tensorDGCat D C`
   (preserving identities, differentials, composition, and `tenSwap ∘ tenSwap = id`).
4. The unit dg-category `unitDGCat k` (one object, endomorphisms `k` in degree `0`)
   satisfies a strict dg-isomorphism between `tensorDGCat (unitDGCat k) C` and `C`
   sending `(PUnit.unit, X) ↦ X` and `1 ⊗ f ↦ f`.

What is not stated: Tabuada's Morita model structure on `dgCat_k`, the derived
tensor product `⊗^L_{dgCat_k^{Mor}}`, or the symmetric monoidal `∞`-category
structure on `L(dgCat_k^{Mor})`.

Credit: @yhay81
-/

namespace OMA.S_mo_385520

open scoped TensorProduct DirectSum

universe u

/-- Sign `(-1)^a ∈ k` for an integer exponent `a : ℤ`. -/
def zsign (k : Type u) [CommRing k] (a : ℤ) : k :=
  (-1 : k) ^ a.natAbs

/-- A small `k`-linear `ℤ`-graded differential graded category. -/
structure DGCat (k : Type u) [CommRing k] where
  Obj : Type u
  hom : Obj → Obj → ℤ → ModuleCat.{u} k
  d : ∀ X Y n, hom X Y n →ₗ[k] hom X Y (n - 1)
  d_sq : ∀ X Y n (f : hom X Y n), d X Y (n - 1) (d X Y n f) = 0
  idHom : ∀ X, hom X X 0
  d_id : ∀ X, d X X 0 (idHom X) = 0
  comp : ∀ X Y Z p q, hom Y Z p →ₗ[k] hom X Y q →ₗ[k] hom X Z (p + q)
  id_comp : ∀ X Y p (f : hom X Y p), comp X Y Y 0 p (idHom Y) f = cast (congrArg (fun m => (hom X Y m : Type u)) (zero_add p).symm) f
  comp_id : ∀ X Y p (f : hom X Y p), comp X X Y p 0 f (idHom X) = cast (congrArg (fun m => (hom X Y m : Type u)) (add_zero p).symm) f
  leibniz : ∀ X Y Z p q (f : hom Y Z p) (g : hom X Y q),
    d X Z (p + q) (comp X Y Z p q f g) =
      cast (congrArg (fun m => (hom X Z m : Type u)) (by omega : p - 1 + q = p + q - 1)) (comp X Y Z (p - 1) q (d Y Z p f) g) +
      zsign k p • cast (congrArg (fun m => (hom X Z m : Type u)) (by omega : p + (q - 1) = p + q - 1)) (comp X Y Z p (q - 1) f (d X Y q g))
  assoc : ∀ W X Y Z p q r (f : hom Y Z p) (g : hom X Y q) (h : hom W X r),
    comp W X Z (p + q) r (comp X Y Z p q f g) h =
      cast (congrArg (fun m => (hom W Z m : Type u)) (by omega : p + (q + r) = (p + q) + r)) (comp W Y Z p (q + r) f (comp W X Y q r g h))

/-- Transport along an equality of degrees in a `DGCat`. -/
def castH {k : Type u} [CommRing k] (C : DGCat k) {X Y : C.Obj} {a b : ℤ} (h : a = b) :
    C.hom X Y a →ₗ[k] C.hom X Y b := by
  subst h; exact LinearMap.id

/-- Degree-`n` morphism module of `C ⊗_k D`. -/
abbrev TenHom {k : Type u} [CommRing k] (C D : DGCat k)
    (X X' : C.Obj) (Y Y' : D.Obj) (n : ℤ) : Type u :=
  ⨁ p : ℤ, ((C.hom X X' p : Type u) ⊗[k] (D.hom Y Y' (n - p) : Type u))

/-- Pure homogeneous tensor `f ⊗ g` in summand `p` of degree `n`. -/
noncomputable def tenOf {k : Type u} [CommRing k] (C D : DGCat k)
    {X X' : C.Obj} {Y Y' : D.Obj} (n p : ℤ)
    (f : C.hom X X' p) (g : D.hom Y Y' (n - p)) : TenHom C D X X' Y Y' n :=
  DirectSum.lof k ℤ (fun r : ℤ => (C.hom X X' r : Type u) ⊗[k] (D.hom Y Y' (n - r) : Type u)) p (f ⊗ₜ[k] g)

/-- Differential on `TenHom C D` satisfying the graded Leibniz rule. -/
noncomputable def tenD {k : Type u} [CommRing k] (C D : DGCat k)
    (X X' : C.Obj) (Y Y' : D.Obj) (n : ℤ) :
    TenHom C D X X' Y Y' n →ₗ[k] TenHom C D X X' Y Y' (n - 1) :=
  DirectSum.toModule k ℤ (TenHom C D X X' Y Y' (n - 1)) fun p =>
    TensorProduct.lift
      { toFun := fun f =>
          { toFun := fun g =>
              tenOf C D (n - 1) (p - 1) (C.d X X' p f) (castH D (by omega) g) +
              zsign k p • tenOf C D (n - 1) p f (castH D (by omega) (D.d Y Y' (n - p) g))
            map_add' := fun g₁ g₂ => by simp only [map_add, tenOf, TensorProduct.tmul_add, smul_add]; abel
            map_smul' := fun r g => by simp only [map_smul, tenOf, TensorProduct.tmul_smul, smul_add, smul_comm (zsign k p) r]; rfl }
        map_add' := fun f₁ f₂ => by
          apply LinearMap.ext; intro g
          change tenOf C D (n - 1) (p - 1) (C.d X X' p (f₁ + f₂)) (castH D _ g) +
              zsign k p • tenOf C D (n - 1) p (f₁ + f₂) (castH D _ (D.d Y Y' (n - p) g)) =
            (tenOf C D (n - 1) (p - 1) (C.d X X' p f₁) (castH D _ g) +
              zsign k p • tenOf C D (n - 1) p f₁ (castH D _ (D.d Y Y' (n - p) g))) +
            (tenOf C D (n - 1) (p - 1) (C.d X X' p f₂) (castH D _ g) +
              zsign k p • tenOf C D (n - 1) p f₂ (castH D _ (D.d Y Y' (n - p) g)))
          simp only [map_add, tenOf, TensorProduct.add_tmul, smul_add]; abel
        map_smul' := fun r f => by
          apply LinearMap.ext; intro g
          change tenOf C D (n - 1) (p - 1) (C.d X X' p (r • f)) (castH D _ g) +
              zsign k p • tenOf C D (n - 1) p (r • f) (castH D _ (D.d Y Y' (n - p) g)) =
            r • (tenOf C D (n - 1) (p - 1) (C.d X X' p f) (castH D _ g) +
              zsign k p • tenOf C D (n - 1) p f (castH D _ (D.d Y Y' (n - p) g)))
          simp only [map_smul, tenOf, ← TensorProduct.smul_tmul', smul_add, smul_comm (zsign k p) r] }

/-- Koszul composition on `TenHom C D`. -/
noncomputable def tenComp {k : Type u} [CommRing k] (C D : DGCat k)
    (X X' X'' : C.Obj) (Y Y' Y'' : D.Obj) (n m : ℤ) :
    TenHom C D X' X'' Y' Y'' n →ₗ[k] TenHom C D X X' Y Y' m →ₗ[k] TenHom C D X X'' Y Y'' (n + m) :=
  DirectSum.toModule k ℤ (TenHom C D X X' Y Y' m →ₗ[k] TenHom C D X X'' Y Y'' (n + m)) fun p =>
    TensorProduct.lift
      { toFun := fun f' =>
          { toFun := fun g' =>
              DirectSum.toModule k ℤ (TenHom C D X X'' Y Y'' (n + m)) fun q =>
                TensorProduct.lift
                  { toFun := fun f =>
                      { toFun := fun g =>
                          zsign k ((n - p) * q) •
                            tenOf C D (n + m) (p + q) (C.comp X X' X'' p q f' f)
                              (castH D (by omega) (D.comp Y Y' Y'' (n - p) (m - q) g' g))
                        map_add' := fun g₁ g₂ => by
                          simp only [tenOf, map_add, TensorProduct.tmul_add, smul_add]
                        map_smul' := fun r g => by
                          simp only [RingHom.id_apply, tenOf, map_smul, TensorProduct.tmul_smul, smul_comm (zsign k _) r] }
                    map_add' := fun f₁ f₂ => by
                      apply LinearMap.ext; intro g
                      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, tenOf, map_add,
                        TensorProduct.add_tmul, smul_add]
                    map_smul' := fun r f => by
                      apply LinearMap.ext; intro g
                      simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                        tenOf, map_smul, ← TensorProduct.smul_tmul', smul_comm (zsign k _) r] }
            map_add' := fun g₁' g₂' => by
              refine DirectSum.linearMap_ext k fun q => TensorProduct.ext' fun f g => ?_
              simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof,
                TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, tenOf, map_add,
                TensorProduct.tmul_add, smul_add]
            map_smul' := fun r g' => by
              refine DirectSum.linearMap_ext k fun q => TensorProduct.ext' fun f g => ?_
              simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.smul_apply, DirectSum.toModule_lof,
                TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, tenOf, map_smul,
                TensorProduct.tmul_smul, smul_comm (zsign k _) r] }
        map_add' := fun f₁' f₂' => by
          apply LinearMap.ext; intro g'
          refine DirectSum.linearMap_ext k fun q => TensorProduct.ext' fun f g => ?_
          simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof,
            TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, tenOf, map_add,
            TensorProduct.add_tmul, smul_add]
        map_smul' := fun r f' => by
          apply LinearMap.ext; intro g'
          refine DirectSum.linearMap_ext k fun q => TensorProduct.ext' fun f g => ?_
          simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.smul_apply, DirectSum.toModule_lof,
            TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, tenOf, map_smul,
            ← TensorProduct.smul_tmul', smul_comm (zsign k _) r] }

/-- Koszul symmetric braiding `C ⊗ D → D ⊗ C` on hom-modules. -/
noncomputable def tenSwap {k : Type u} [CommRing k] (C D : DGCat k)
    (X X' : C.Obj) (Y Y' : D.Obj) (n : ℤ) :
    TenHom C D X X' Y Y' n →ₗ[k] TenHom D C Y Y' X X' n :=
  DirectSum.toModule k ℤ (TenHom D C Y Y' X X' n) fun p =>
    TensorProduct.lift
      { toFun := fun f =>
          { toFun := fun g =>
              zsign k (p * (n - p)) • tenOf D C n (n - p) g (castH C (by omega) f)
            map_add' := fun g₁ g₂ => by simp only [tenOf, TensorProduct.add_tmul, map_add, smul_add]
            map_smul' := fun r g => by simp only [RingHom.id_apply, tenOf, ← TensorProduct.smul_tmul', map_smul, smul_comm (zsign k _) r] }
        map_add' := fun f₁ f₂ => by
          apply LinearMap.ext; intro g
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, tenOf, map_add,
            TensorProduct.tmul_add, smul_add]
        map_smul' := fun r f => by
          apply LinearMap.ext; intro g
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            tenOf, map_smul, TensorProduct.tmul_smul, smul_comm (zsign k _) r] }

/-- The identity morphism in `TenHom C D X X Y Y 0`. -/
noncomputable def tenId {k : Type u} [CommRing k] (C D : DGCat k) (X : C.Obj) (Y : D.Obj) :
    TenHom C D X X Y Y 0 :=
  tenOf C D 0 0 (C.idHom X) (D.idHom Y)

/-- The unit dg-category `I_k` with one object and endomorphisms `k` in degree `0`. -/
def unitDGCat (k : Type u) [CommRing k] : DGCat k where
  Obj := PUnit
  hom _ _ n := ModuleCat.of k (PLift (n = 0) → k)
  d _ _ _ := 0
  d_sq _ _ _ _ := rfl
  idHom _ := fun _ => (1 : k)
  d_id _ := rfl
  comp _ _ _ p q :=
    { toFun := fun a =>
        { toFun := fun b => fun _ =>
            if h : p = 0 ∧ q = 0 then a ⟨h.1⟩ * b ⟨h.2⟩ else 0
          map_add' := fun _ _ => by funext _; split_ifs <;> simp [mul_add]
          map_smul' := fun _ _ => by funext _; split_ifs <;> simp [mul_left_comm] }
      map_add' := fun _ _ => LinearMap.ext fun _ => funext fun _ => by split_ifs <;> simp [add_mul]
      map_smul' := fun _ _ => LinearMap.ext fun _ => funext fun _ => by split_ifs <;> simp [mul_assoc] }
  id_comp _ _ p f := by
    funext h
    have hp : p = 0 := by have := h.down; omega
    subst hp; simp; exact congrArg f (Subsingleton.elim _ _)
  comp_id _ _ p f := by
    funext h
    have hp : p = 0 := by have := h.down; omega
    subst hp; simp; exact congrArg f (Subsingleton.elim _ _)
  leibniz _ _ _ p q _ _ := by
    have h0 : ∀ {a b : ℤ} (heq : a = b) (x : PLift (a = 0) → k) (s : PLift (b = 0)),
        (∀ t, x t = 0) → cast (congrArg (fun m => (ModuleCat.of k (PLift (m = 0) → k) : Type u)) heq) x s = 0 := by
      intro a b heq; subst heq; intro x s hx; exact hx s
    funext h
    change (0 : k) = _ + zsign k p * _
    refine (by simp : (0 : k) = 0 + zsign k p * 0).trans ?_
    refine congrArg₂ (· + ·) ?_ (congrArg (zsign k p * ·) ?_)
    · exact (h0 (by omega : p - 1 + q = p + q - 1) _ h fun _ => by dsimp only; split_ifs; exact zero_mul _; rfl).symm
    · exact (h0 (by omega : p + (q - 1) = p + q - 1) _ h fun _ => by dsimp only; split_ifs; exact mul_zero _; rfl).symm
  assoc _ _ _ _ p q r f g h := by
    have h0 : ∀ {a b : ℤ} (heq : a = b) (x : PLift (a = 0) → k) (s : PLift (b = 0)),
        (∀ t, x t = 0) → cast (congrArg (fun m => (ModuleCat.of k (PLift (m = 0) → k) : Type u)) heq) x s = 0 := by
      intro a b heq; subst heq; intro x s hx; exact hx s
    funext hx
    by_cases hall : p = 0 ∧ q = 0 ∧ r = 0
    · rcases hall with ⟨rfl, rfl, rfl⟩; simp [mul_assoc]
    · have hl : (if h1 : p + q = 0 ∧ r = 0 then (if h2 : p = 0 ∧ q = 0 then f ⟨h2.1⟩ * g ⟨h2.2⟩ else (0 : k)) * h ⟨h1.2⟩ else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h2.1, h2.2, h1.2⟩ hall
        · exact zero_mul _
        · rfl
      have hr : ∀ _t : PLift (p + (q + r) = 0),
          (if h1 : p = 0 ∧ q + r = 0 then f ⟨h1.1⟩ * (if h2 : q = 0 ∧ r = 0 then g ⟨h2.1⟩ * h ⟨h2.2⟩ else (0 : k)) else 0) = 0 := by
        intro _t; split_ifs with h1 h2
        · exact absurd ⟨h1.1, h2.1, h2.2⟩ hall
        · exact mul_zero _
        · rfl
      exact hl.trans (h0 (add_assoc p q r).symm _ hx hr).symm

theorem main : ∀ (k : Type u) [CommRing k] (C D : DGCat k), (∀ (X X' : C.Obj) (Y Y' : D.Obj) (n : ℤ) (u : TenHom C D X X' Y Y' n), tenD C D X X' Y Y' (n - 1) (tenD C D X X' Y Y' n u) = 0) ∧ (∀ (X : C.Obj) (Y : D.Obj), tenD C D X X Y Y 0 (tenId C D X Y) = 0) ∧ (∀ (X X' : C.Obj) (Y Y' : D.Obj) (n : ℤ) (u : TenHom C D X X' Y Y' n), tenComp C D X X' X' Y Y' Y' 0 n (tenId C D X' Y') u = cast (congrArg (TenHom C D X X' Y Y') (zero_add n).symm) u ∧ tenComp C D X X X' Y Y Y' n 0 u (tenId C D X Y) = cast (congrArg (TenHom C D X X' Y Y') (add_zero n).symm) u) ∧ (∀ (X X' X'' : C.Obj) (Y Y' Y'' : D.Obj) (n m : ℤ) (u : TenHom C D X' X'' Y' Y'' n) (v : TenHom C D X X' Y Y' m), tenD C D X X'' Y Y'' (n + m) (tenComp C D X X' X'' Y Y' Y'' n m u v) = cast (congrArg (TenHom C D X X'' Y Y'') (by omega : n - 1 + m = n + m - 1)) (tenComp C D X X' X'' Y Y' Y'' (n - 1) m (tenD C D X' X'' Y' Y'' n u) v) + zsign k n • cast (congrArg (TenHom C D X X'' Y Y'') (by omega : n + (m - 1) = n + m - 1)) (tenComp C D X X' X'' Y Y' Y'' n (m - 1) u (tenD C D X X' Y Y' m v))) ∧ (∀ (W X Y Z : C.Obj) (W' X' Y' Z' : D.Obj) (n m r : ℤ) (u : TenHom C D Y Z Y' Z' n) (v : TenHom C D X Y X' Y' m) (w : TenHom C D W X W' X' r), tenComp C D W X Z W' X' Z' (n + m) r (tenComp C D X Y Z X' Y' Z' n m u v) w = cast (congrArg (TenHom C D W Z W' Z') (by omega : n + (m + r) = (n + m) + r)) (tenComp C D W Y Z W' Y' Z' n (m + r) u (tenComp C D W X Y W' X' Y' m r v w))) ∧ ((∀ (X : C.Obj) (Y : D.Obj), tenSwap C D X X Y Y 0 (tenId C D X Y) = tenId D C Y X) ∧ (∀ (X X' : C.Obj) (Y Y' : D.Obj) (n : ℤ) (u : TenHom C D X X' Y Y' n), tenSwap C D X X' Y Y' (n - 1) (tenD C D X X' Y Y' n u) = tenD D C Y Y' X X' n (tenSwap C D X X' Y Y' n u) ∧ tenSwap D C Y Y' X X' n (tenSwap C D X X' Y Y' n u) = u) ∧ (∀ (X X' X'' : C.Obj) (Y Y' Y'' : D.Obj) (n m : ℤ) (u : TenHom C D X' X'' Y' Y'' n) (v : TenHom C D X X' Y Y' m), tenSwap C D X X'' Y Y'' (n + m) (tenComp C D X X' X'' Y Y' Y'' n m u v) = tenComp D C Y Y' Y'' X X' X'' n m (tenSwap C D X' X'' Y' Y'' n u) (tenSwap C D X X' Y Y' m v))) ∧ (∀ (X X' : C.Obj) (n : ℤ), ∃ e : TenHom (unitDGCat k) C PUnit.unit PUnit.unit X X' n ≃ₗ[k] C.hom X X' n, ∀ (f : C.hom X X' n), e (tenOf (unitDGCat k) C n 0 (fun _ => (1 : k)) (castH C (by omega) f)) = f) := by sorry

end OMA.S_mo_385520
