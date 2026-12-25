import Mathlib

/-!
# Field-Extension Descent of Quasi-Isomorphisms and Cohomology Base Change

Source: https://mathoverflow.net/questions/306743

MathOverflow question 306743 asks whether real formality descends to rational
formality for Hopf cooperads, recalling Halperin-Stasheff (Corollary 6.9) on
descent of formality of `A^*_{PL}(X)` along field extensions `ℚ ↪ 𝕂` and
Guillén Santos-Navarro-Pascual-Roig (Theorem 6.2.1) on descent of formality of
chain operads `P ⊗_k K` along field extensions `k ↪ K`.

This statement formalizes the foundational cochain-level base-change and
descent theorems for arbitrary field extensions `K / k` and arbitrary
`ℤ`-graded cochain complexes of `k`-vector spaces:
1. Scalar extension `baseChange K C` of a `ℤ`-graded cochain complex `C` of
   `k`-vector spaces (modeled with `ModuleCat.{u} k`) carries the `K`-linear
   differential `id_K ⊗ d` satisfying `d² = 0`, and induces a `K`-linear
   cochain map `mapBC K φ` from every `k`-linear cochain map `φ : C → D`.
2. Cohomology commutes with scalar extension (base change): for every degree
   `n : ℤ`, there is a `K`-linear equivalence
   `H^n(K ⊗_k C) ≃ₗ[K] K ⊗_k H^n(C)` sending `[α ⊗ z]` to `α ⊗ [z]` for
   cocycles `z`.
3. Faithful descent of quasi-isomorphisms: a cochain map `φ : C → D` over `k`
   is a quasi-isomorphism (induces a bijection on `H^n` for all `n : ℤ`)
   **if and only if** `id_K ⊗ φ : K ⊗_k C → K ⊗_k D` is a quasi-isomorphism
   over `K`.
4. Every cochain complex `C` of `k`-vector spaces is formal as a cochain
   complex: equipping `H(C)` with the zero differential, there exists a
   quasi-isomorphism `ψ : H(C) → C`.

What is not stated: multiplicative cdga/operad formality descent
(Halperin-Stasheff Corollary 6.9 and Guillén Santos-Navarro-Pascual-Roig
Theorem 6.2.1), `A^*_{PL}(X)`, or Hopf cooperads.

Credit: @yhay81
-/

namespace OMA.S_mo_306743

open CategoryTheory
open scoped TensorProduct

universe u

/-- A `ℤ`-graded cochain complex of vector spaces over a field `k`. -/
structure CochainCat (k : Type u) [Field k] where
  V : ℤ → ModuleCat.{u} k
  d : ∀ n : ℤ, V n →ₗ[k] V (n + 1)
  d_sq : ∀ (n : ℤ) (x : V n), d (n + 1) (d n x) = 0

/-- Cochain map between `CochainCat k` objects. -/
structure CochainCatMap {k : Type u} [Field k] (C D : CochainCat k) where
  f : ∀ n : ℤ, C.V n →ₗ[k] D.V n
  comm : ∀ (n : ℤ) (x : C.V n), f (n + 1) (C.d n x) = D.d n (f n x)

/-- Previous differential `d^{n-1} : C^{n-1} →ₗ[k] C^n`. -/
def prevD {k : Type u} [Field k] (C : CochainCat k) (n : ℤ) : C.V (n - 1) →ₗ[k] C.V n :=
  have h : n - 1 + 1 = n := by omega
  (ModuleCat.homEquiv (eqToHom (congrArg C.V h))).comp (C.d (n - 1))

/-- Cocycles `Z^n(C) = ker(d^n)`. -/
def ZSub {k : Type u} [Field k] (C : CochainCat k) (n : ℤ) : Submodule k (C.V n) :=
  LinearMap.ker (C.d n)

/-- Coboundaries `B^n(C) ⊆ Z^n(C)`. -/
def BSub {k : Type u} [Field k] (C : CochainCat k) (n : ℤ) : Submodule k (ZSub C n) :=
  (LinearMap.range (prevD C n)).comap (ZSub C n).subtype

/-- Degree-`n` cohomology `H^n(C) = Z^n(C) / B^n(C)`. -/
abbrev HGrp {k : Type u} [Field k] (C : CochainCat k) (n : ℤ) : Type u :=
  ZSub C n ⧸ BSub C n

/-- Induced map on cohomology `H^n(f) : H^n(C) →ₗ[k] H^n(D)`. -/
def mapH {k : Type u} [Field k] {C D : CochainCat k} (φ : CochainCatMap C D) (n : ℤ) :
    HGrp C n →ₗ[k] HGrp D n :=
  Submodule.liftQ (BSub C n)
    ((BSub D n).mkQ.comp
      ({ toFun := fun z => ⟨φ.f n z.1, by
          rw [ZSub, LinearMap.mem_ker, ← φ.comm n z.1, LinearMap.mem_ker.mp z.2, map_zero]⟩
         map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
         map_smul' := fun r x => Subtype.ext (map_smul (φ.f n) r x.1) } : ZSub C n →ₗ[k] ZSub D n))
    (by
      intro z hz
      change (BSub D n).mkQ ⟨φ.f n z.1, _⟩ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rcases hz with ⟨w, hw⟩
      refine ⟨φ.f (n - 1) w, ?_⟩
      change prevD D n (φ.f (n - 1) w) = φ.f n ((ZSub C n).subtype z)
      rw [← hw]
      have hcomm : ∀ (m : ℤ) (h : m + 1 = n) (x : C.V m),
          (ModuleCat.homEquiv (eqToHom (congrArg D.V h))) (D.d m (φ.f m x)) =
          φ.f n ((ModuleCat.homEquiv (eqToHom (congrArg C.V h))) (C.d m x)) := by
        intro m h x; subst h; exact (φ.comm m x).symm
      exact hcomm (n - 1) (by omega) w)

/-- A cochain map is a quasi-isomorphism if it induces a bijection on `H^n` in every degree. -/
def IsQIso {k : Type u} [Field k] {C D : CochainCat k} (φ : CochainCatMap C D) : Prop :=
  ∀ n : ℤ, Function.Bijective (mapH φ n)

/-- Scalar extension `K ⊗_k C` of a cochain complex along a field extension `K / k`. -/
def baseChange {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] (C : CochainCat k) :
    CochainCat K where
  V n := ModuleCat.of K (K ⊗[k] C.V n)
  d n := LinearMap.baseChange K (C.d n)
  d_sq n x := by
    induction x using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | tmul α v => simp [LinearMap.baseChange_tmul, C.d_sq]
    | add a b ha hb => simp [map_add, ha, hb]

/-- Scalar extension of a cochain map `K ⊗_k φ`. -/
def mapBC {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    {C D : CochainCat k} (φ : CochainCatMap C D) : CochainCatMap (baseChange K C) (baseChange K D) where
  f n := LinearMap.baseChange K (φ.f n)
  comm n x := by
    induction x using TensorProduct.induction_on with
    | zero =>
      change (LinearMap.baseChange K (φ.f (n + 1))) ((LinearMap.baseChange K (C.d n)) 0) =
        (LinearMap.baseChange K (D.d n)) ((LinearMap.baseChange K (φ.f n)) 0)
      rw [map_zero, map_zero, map_zero, map_zero]
    | tmul α v =>
      change (LinearMap.baseChange K (φ.f (n + 1))) ((LinearMap.baseChange K (C.d n)) (α ⊗ₜ[k] v)) =
        (LinearMap.baseChange K (D.d n)) ((LinearMap.baseChange K (φ.f n)) (α ⊗ₜ[k] v))
      have h1 := LinearMap.baseChange_tmul (A := K) (C.d n) α v
      have h2 := LinearMap.baseChange_tmul (A := K) (φ.f (n + 1)) α (C.d n v)
      have h3 := LinearMap.baseChange_tmul (A := K) (φ.f n) α v
      have h4 := LinearMap.baseChange_tmul (A := K) (D.d n) α (φ.f n v)
      rw [h1, h2, h3, h4, φ.comm]
    | add a b ha hb =>
      change (LinearMap.baseChange K (φ.f (n + 1))) ((LinearMap.baseChange K (C.d n)) (a + b)) =
        (LinearMap.baseChange K (D.d n)) ((LinearMap.baseChange K (φ.f n)) (a + b))
      rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) ha hb

/-- The cohomology complex `H(C)` equipped with zero differential. -/
def homolCx {k : Type u} [Field k] (C : CochainCat k) : CochainCat k where
  V n := ModuleCat.of k (HGrp C n)
  d _ := 0
  d_sq _ _ := rfl

theorem main : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], (∀ (C : CochainCat k) (n : ℤ), ∃ e : HGrp (baseChange K C) n ≃ₗ[K] (K ⊗[k] HGrp C n), ∀ (α : K) (z : ZSub C n), e (Submodule.Quotient.mk ⟨α ⊗ₜ[k] z.1, by exact (LinearMap.baseChange_tmul (A := K) (C.d n) α z.1).trans (by rw [LinearMap.mem_ker.mp z.2, TensorProduct.tmul_zero]; rfl)⟩) = α ⊗ₜ[k] Submodule.Quotient.mk z) ∧ (∀ (C D : CochainCat k) (φ : CochainCatMap C D), IsQIso φ ↔ IsQIso (mapBC K φ)) ∧ (∀ C : CochainCat k, ∃ ψ : CochainCatMap (homolCx C) C, IsQIso ψ) := by sorry

end OMA.S_mo_306743
