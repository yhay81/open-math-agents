import OMAStatements.S_mo_439383
import Mathlib

open OMA.S_mo_439383

private lemma exists_splitting {K V0 V1 : Type} [Field K]
    [AddCommGroup V0] [Module K V0] [AddCommGroup V1] [Module K V1]
    (C : TwoPer K V0 V1) :
    ∃ (p : V0 →ₗ[K] C.H0) (s : C.H0 →ₗ[K] LinearMap.ker C.d0),
      (∀ y : V1, p (C.d1 y) = 0) ∧
      (∀ z : LinearMap.ker C.d0, p z.1 = C.B0.mkQ z) ∧
      (∀ h : C.H0, C.B0.mkQ (s h) = h) := by
  obtain ⟨Kcomp, hKcomp⟩ := Submodule.exists_isCompl (LinearMap.ker C.d0)
  obtain ⟨Bcomp, hBcomp⟩ := Submodule.exists_isCompl C.B0
  let projKer : V0 →ₗ[K] LinearMap.ker C.d0 :=
    Submodule.projectionOnto (LinearMap.ker C.d0) Kcomp hKcomp
  let p : V0 →ₗ[K] C.H0 := C.B0.mkQ.comp projKer
  let qRestr : Bcomp →ₗ[K] C.H0 := C.B0.mkQ.comp Bcomp.subtype
  have hqbij : Function.Bijective qRestr := by
    constructor
    · intro x y hxy
      have h0 : C.B0.mkQ (x.1 - y.1) = 0 := by
        rw [map_sub]
        change qRestr x - qRestr y = 0
        rw [hxy, sub_self]
      have hmem : x.1 - y.1 ∈ C.B0 := (Submodule.Quotient.mk_eq_zero C.B0).mp h0
      have hdisj : x.1 - y.1 ∈ C.B0 ⊓ Bcomp := ⟨hmem, Bcomp.sub_mem x.2 y.2⟩
      rw [hBcomp.inf_eq_bot] at hdisj
      exact Subtype.ext (sub_eq_zero.mp hdisj)
    · intro h
      refine Quotient.inductionOn h fun z => ?_
      have hz : z ∈ C.B0 ⊔ Bcomp := by rw [hBcomp.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hz
      obtain ⟨b, hb, c, hc, rfl⟩ := hz
      refine ⟨⟨c, hc⟩, ?_⟩
      change C.B0.mkQ c = C.B0.mkQ (b + c)
      rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero C.B0).mpr hb, zero_add]
  let e : Bcomp ≃ₗ[K] C.H0 := LinearEquiv.ofBijective qRestr hqbij
  let s : C.H0 →ₗ[K] LinearMap.ker C.d0 := Bcomp.subtype.comp e.symm.toLinearMap
  refine ⟨p, s, ?_, ?_, ?_⟩
  · intro y
    have hy : C.d1 y ∈ LinearMap.ker C.d0 :=
      LinearMap.mem_ker.mpr (LinearMap.congr_fun C.d01 y)
    have hproj : projKer (C.d1 y) = ⟨C.d1 y, hy⟩ :=
      Submodule.projectionOnto_apply_left hKcomp ⟨C.d1 y, hy⟩
    change C.B0.mkQ (projKer (C.d1 y)) = 0
    rw [hproj]
    exact (Submodule.Quotient.mk_eq_zero C.B0).mpr (LinearMap.mem_range.mpr ⟨y, rfl⟩)
  · intro z
    change C.B0.mkQ (projKer z.1) = C.B0.mkQ z
    have hproj : projKer z.1 = z := Submodule.projectionOnto_apply_left hKcomp z
    rw [hproj]
  · intro h
    exact e.apply_symm_apply h

private lemma finrank_H0_add {K V0 V1 : Type} [Field K]
    [AddCommGroup V0] [Module K V0] [FiniteDimensional K V0]
    [AddCommGroup V1] [Module K V1]
    (C : TwoPer K V0 V1) :
    Module.finrank K C.H0 + Module.finrank K (LinearMap.range C.d1) +
      Module.finrank K (LinearMap.range C.d0) = Module.finrank K V0 := by
  have hle : LinearMap.range C.d1 ≤ LinearMap.ker C.d0 := by
    rintro _ ⟨y, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun C.d01 y)
  have heq_B0 : Module.finrank K C.B0 = Module.finrank K (LinearMap.range C.d1) := by
    let e : C.B0 ≃ₗ[K] LinearMap.range C.d1 :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have hq : Module.finrank K C.H0 + Module.finrank K C.B0 =
      Module.finrank K (LinearMap.ker C.d0) :=
    Submodule.finrank_quotient_add_finrank C.B0
  have hrn : Module.finrank K (LinearMap.range C.d0) + Module.finrank K (LinearMap.ker C.d0) =
      Module.finrank K V0 :=
    LinearMap.finrank_range_add_finrank_ker C.d0
  omega

theorem OMA.solution : type_of% @OMA.S_mo_439383.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: classification
    intro K V0 V1 W0 W1 _ _ _ _ _ _ _ _ _ _ _ _ _ C D
    constructor
    · rintro ⟨f, h0, h1⟩
      exact ⟨(LinearEquiv.ofBijective f.H0map h0).finrank_eq,
        (LinearEquiv.ofBijective f.swap.H0map h1).finrank_eq⟩
    · rintro ⟨hd0, hd1⟩
      have he0 : Nonempty (C.H0 ≃ₗ[K] D.H0) :=
        ⟨LinearEquiv.ofFinrankEq C.H0 D.H0 hd0⟩
      have he1 : Nonempty (C.swap.H0 ≃ₗ[K] D.swap.H0) :=
        ⟨LinearEquiv.ofFinrankEq C.swap.H0 D.swap.H0 hd1⟩
      obtain ⟨e0⟩ := he0
      obtain ⟨e1⟩ := he1
      obtain ⟨pC, _, hpC_d, hpC_ker, _⟩ := exists_splitting C
      obtain ⟨_, sD, _, _, hsD⟩ := exists_splitting D
      obtain ⟨pC', _, hpC'_d, hpC'_ker, _⟩ := exists_splitting C.swap
      obtain ⟨_, sD', _, _, hsD'⟩ := exists_splitting D.swap
      let f0 : V0 →ₗ[K] W0 := (LinearMap.ker D.d0).subtype.comp (sD.comp (e0.toLinearMap.comp pC))
      let f1 : V1 →ₗ[K] W1 := (LinearMap.ker D.d1).subtype.comp (sD'.comp (e1.toLinearMap.comp pC'))
      let f : Hom C D :=
        { f0 := f0
          f1 := f1
          c0 := by
            ext x
            change f1 (C.d0 x) = D.d0 (f0 x)
            have hl : f1 (C.d0 x) = 0 := by
              change (sD' (e1 (pC' (C.swap.d1 x)))).1 = 0
              rw [hpC'_d x, map_zero, map_zero]; rfl
            have hr : D.d0 (f0 x) = 0 := LinearMap.mem_ker.mp (sD (e0 (pC x))).2
            rw [hl, hr]
          c1 := by
            ext y
            change f0 (C.d1 y) = D.d1 (f1 y)
            have hl : f0 (C.d1 y) = 0 := by
              change (sD (e0 (pC (C.d1 y)))).1 = 0
              rw [hpC_d y, map_zero, map_zero]; rfl
            have hr : D.d1 (f1 y) = 0 := LinearMap.mem_ker.mp (sD' (e1 (pC' y))).2
            rw [hl, hr] }
      have hH0 : f.H0map = e0.toLinearMap := by
        ext z
        change D.B0.mkQ ⟨f0 z.1, _⟩ = e0 (C.B0.mkQ z)
        have hsub : (⟨f0 z.1, (sD (e0 (pC z.1))).2⟩ : LinearMap.ker D.d0) = sD (e0 (pC z.1)) :=
          Subtype.ext rfl
        rw [hsub, hpC_ker z, hsD]
      have hH1 : f.swap.H0map = e1.toLinearMap := by
        ext z
        refine (congrArg D.swap.B0.mkQ (Subtype.ext rfl :
          (f.swap.f0.restrict _ z : LinearMap.ker D.swap.d0) = sD' (e1 (pC' z.1)))).trans ?_
        rw [hpC'_ker z, hsD']; rfl
      exact ⟨f, by rw [hH0]; exact e0.bijective, by rw [hH1]; exact e1.bijective⟩
  · -- Part 2: every pair of homology dimensions occurs
    intro K _ a b
    let C : TwoPer K (Fin a → K) (Fin b → K) := ⟨0, 0, by simp, by simp⟩
    have h0 := finrank_H0_add C
    have h1 := finrank_H0_add C.swap
    have hr0 : Module.finrank K (LinearMap.range C.d0) = 0 := by
      change Module.finrank K (LinearMap.range (0 : (Fin a → K) →ₗ[K] (Fin b → K))) = 0
      simp
    have hr1 : Module.finrank K (LinearMap.range C.d1) = 0 := by
      change Module.finrank K (LinearMap.range (0 : (Fin b → K) →ₗ[K] (Fin a → K))) = 0
      simp
    rw [hr0, hr1, Module.finrank_fin_fun] at h0
    have hr0' : Module.finrank K (LinearMap.range C.swap.d0) = 0 := hr1
    have hr1' : Module.finrank K (LinearMap.range C.swap.d1) = 0 := hr0
    rw [hr0', hr1', Module.finrank_fin_fun] at h1
    exact ⟨C, by omega, by omega⟩
  · -- Part 3: Euler characteristic
    intro K V0 V1 _ _ _ _ _ _ _ C
    have h0 := finrank_H0_add C
    have h1 := finrank_H0_add C.swap
    change Module.finrank K C.swap.H0 + Module.finrank K (LinearMap.range C.d0) +
      Module.finrank K (LinearMap.range C.d1) = Module.finrank K V1 at h1
    omega
