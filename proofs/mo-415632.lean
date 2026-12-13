import OMAStatements.S_mo_415632
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open Polynomial

namespace OMA_Helpers

abbrev R := (ℚ[X])[X]

private noncomputable def x : R := C Polynomial.X
private noncomputable def y : R := Polynomial.X
private noncomputable def I : Ideal R := Ideal.span ({x, y} : Set R)

private lemma x_mem_I : x ∈ I := Ideal.subset_span (by simp)
private lemma y_mem_I : y ∈ I := Ideal.subset_span (by simp)

private lemma x_ne_zero : x ≠ 0 := by
  simp [x]

private lemma y_ne_zero : y ≠ 0 := Polynomial.X_ne_zero

private noncomputable def mulMap : R →ₗ[R] Module.Dual R I where
  toFun r :=
    { toFun := fun m => r * m.1
      map_add' := fun m₁ m₂ => mul_add r m₁.1 m₂.1
      map_smul' := fun c m => by
        simp only [Submodule.coe_smul_of_tower, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' r₁ r₂ := by
    apply LinearMap.ext
    intro m
    exact add_mul r₁ r₂ m.1
  map_smul' c r := by
    apply LinearMap.ext
    intro m
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

private lemma mulMap_bijective : Function.Bijective mulMap := by
  constructor
  · intro r₁ r₂ h
    have hval := LinearMap.congr_fun h ⟨y, y_mem_I⟩
    exact mul_right_cancel₀ y_ne_zero hval
  · intro f
    have hcomm : x * f ⟨y, y_mem_I⟩ = y * f ⟨x, x_mem_I⟩ := by
      have h1 : x * f ⟨y, y_mem_I⟩ = f (x • ⟨y, y_mem_I⟩) := (f.map_smul x ⟨y, y_mem_I⟩).symm
      have h2 : y * f ⟨x, x_mem_I⟩ = f (y • ⟨x, x_mem_I⟩) := (f.map_smul y ⟨x, x_mem_I⟩).symm
      have heq : x • (⟨y, y_mem_I⟩ : I) = y • (⟨x, x_mem_I⟩ : I) := by
        apply Subtype.ext
        change x * y = y * x
        ring
      rw [h1, h2, heq]
    have heval : Polynomial.X * (f ⟨y, y_mem_I⟩).eval 0 = 0 := by
      have h0 := congrArg (Polynomial.eval 0) hcomm
      simpa [x, y] using h0
    have hroot : (f ⟨y, y_mem_I⟩).IsRoot 0 :=
      (mul_eq_zero.mp heval).resolve_left Polynomial.X_ne_zero
    have hdvd : y ∣ f ⟨y, y_mem_I⟩ := by
      have h := Polynomial.dvd_iff_isRoot.mpr hroot
      simpa [y] using h
    obtain ⟨r, hr⟩ := hdvd
    have hfx : f ⟨x, x_mem_I⟩ = x * r := by
      have h1 : y * f ⟨x, x_mem_I⟩ = y * (x * r) := by
        rw [← hcomm, hr]
        ring
      exact mul_left_cancel₀ y_ne_zero h1
    refine ⟨r, ?_⟩
    apply LinearMap.ext
    intro m
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp m.2
    have hm : m = a • (⟨x, x_mem_I⟩ : I) + b • (⟨y, y_mem_I⟩ : I) := by
      apply Subtype.ext
      change m.1 = a * x + b * y
      exact hab.symm
    calc mulMap r m = r * m.1 := rfl
      _ = r * (a * x + b * y) := by rw [← hab]
      _ = a * (x * r) + b * (y * r) := by ring
      _ = a * f ⟨x, x_mem_I⟩ + b * f ⟨y, y_mem_I⟩ := by rw [hfx, hr]
      _ = f (a • ⟨x, x_mem_I⟩ + b • ⟨y, y_mem_I⟩) := by
        simp only [map_add, map_smul, smul_eq_mul]
      _ = f m := by rw [← hm]

private noncomputable def dualEquiv : Module.Dual R I ≃ₗ[R] R :=
  (LinearEquiv.ofBijective mulMap mulMap_bijective).symm

private noncomputable def ddualEquiv : Module.Dual R (Module.Dual R I) ≃ₗ[R] R :=
  (LinearEquiv.arrowCongr dualEquiv (LinearEquiv.refl R R)).trans
    (LinearMap.ringLmapEquivSelf R R R)

private noncomputable def tdualEquiv :
    Module.Dual R (Module.Dual R (Module.Dual R I)) ≃ₗ[R] R :=
  (LinearEquiv.arrowCongr ddualEquiv (LinearEquiv.refl R R)).trans
    (LinearMap.ringLmapEquivSelf R R R)

private lemma not_equiv_R : IsEmpty (I ≃ₗ[R] R) := by
  refine ⟨fun e => ?_⟩
  let g : R := (e.symm 1).1
  obtain ⟨a, ha⟩ := e.symm.surjective ⟨x, x_mem_I⟩
  obtain ⟨b, hb⟩ := e.symm.surjective ⟨y, y_mem_I⟩
  have hag : a * g = x := by
    have h := congrArg Subtype.val ha
    have hsmul : e.symm a = a • e.symm 1 := by
      simpa using e.symm.map_smul a 1
    rw [hsmul] at h
    exact h
  have hbg : b * g = y := by
    have h := congrArg Subtype.val hb
    have hsmul : e.symm b = b • e.symm 1 := by
      simpa using e.symm.map_smul b 1
    rw [hsmul] at h
    exact h
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hag
    exact x_ne_zero hag.symm
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hag
    exact x_ne_zero hag.symm
  have hdeg : g.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hag
    rw [Polynomial.natDegree_mul ha0 hg0] at h
    have hxdeg : x.natDegree = 0 := Polynomial.natDegree_C Polynomial.X
    omega
  have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hcoeff : b.coeff 1 * g.coeff 0 = 1 := by
    have h := congrArg (fun p => p.coeff 1) hbg
    rw [hgC, Polynomial.coeff_mul_C] at h
    simpa [y] using h
  have h1_mem : (1 : R) ∈ I := by
    have h1eq : C (b.coeff 1) * g = 1 := by
      rw [hgC, ← map_mul, hcoeff, map_one]
    rw [← h1eq]
    exact I.mul_mem_left (C (b.coeff 1)) (e.symm 1).2
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp h1_mem
  have h00 := congrArg (fun p : R => (p.eval 0).eval 0) huv
  simp [x, y] at h00

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_415632.main := by
  refine ⟨R, inferInstance, inferInstance, inferInstance, I, inferInstance, inferInstance,
    ?_, inferInstance, ⟨dualEquiv.trans tdualEquiv.symm⟩, ?_⟩
  · exact Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.toFinite _))
  · exact ⟨fun e => not_equiv_R.false (e.trans ddualEquiv)⟩
