import OMAStatements.S_mo_133378
import Mathlib

open OMA.S_mo_133378 CategoryTheory CategoryTheory.Abelian in
theorem OMA.solution : type_of% @OMA.S_mo_133378.main := by
  intro k _
  refine ⟨k, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro M N hM hN
  have hExt_zero : ∀ n : ℕ, 0 < n → Subsingleton (Ext M N n) := by
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      have : Projective M := ModuleCat.projective_of_free (Module.Free.chooseBasis k M)
      exact Ext.subsingleton_of_projective M N n
  by_cases hMsub : Subsingleton M
  · refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun U _ _ n => ?_⟩
    cases n with
    | zero =>
      rw [eq_top_iff]
      intro x _
      have hx0 : x = 0 := by
        apply (Ext.homEquiv₀ (X := M) (Y := N)).injective
        ext m
        have hm : m = 0 := Subsingleton.elim m 0
        rw [hm, map_zero]
        have : (Ext.homEquiv₀ (0 : Ext M N 0)) = 0 := by
          apply (Ext.homEquiv₀ (X := M) (Y := N)).symm.injective
          simp [Ext.homEquiv₀_symm_apply, Ext.mk₀_zero]
        rw [this]; rfl
      rw [hx0]; exact (U 0).zero_mem
    | succ n =>
      have := hExt_zero (n + 1) (Nat.succ_pos n)
      rw [eq_top_iff]
      intro x _
      rw [Subsingleton.elim x 0]
      exact (U (n + 1)).zero_mem
  · have hMnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hMsub
    let bM := Module.finBasis k M
    let bN := Module.finBasis k N
    have hdimM : 0 < Module.finrank k M := Module.finrank_pos
    let i0 : Fin (Module.finrank k M) := ⟨0, hdimM⟩
    let e0 : M := bM i0
    let φ0 : M →ₗ[k] k := bM.coord i0
    have hφe0 : φ0 e0 = 1 := by simp [φ0, e0, Module.Basis.coord_apply]
    let r := Module.finrank k N
    let gHom : Fin r → (M ⟶ N) := fun j =>
      ModuleCat.ofHom (φ0.smulRight (bN j))
    let gExt : Fin r → Ext M N 0 := fun j => Ext.mk₀ (gHom j)
    refine ⟨r, fun _ => 0, gExt, fun U hgen hcomp n => ?_⟩
    cases n with
    | succ n =>
      have := hExt_zero (n + 1) (Nat.succ_pos n)
      rw [eq_top_iff]
      intro x _
      rw [Subsingleton.elim x 0]
      exact (U (n + 1)).zero_mem
    | zero =>
      rw [eq_top_iff]
      intro x _
      let h : M ⟶ N := Ext.homEquiv₀ x
      let aHom : Fin r → (M ⟶ M) := fun j =>
        ModuleCat.ofHom (((bN.coord j).comp h.hom).smulRight e0)
      let aExt : Fin r → Ext M M 0 := fun j => Ext.mk₀ (aHom j)
      have hsum_eq : h = ∑ j : Fin r, aHom j ≫ gHom j := by
        ext m
        rw [ModuleCat.hom_sum]
        change h.hom m = (∑ j : Fin r, (aHom j ≫ gHom j).hom) m
        rw [LinearMap.sum_apply]
        have hterm : ∀ j : Fin r, (aHom j ≫ gHom j).hom m = bN.repr (h.hom m) j • bN j := by
          intro j
          change (φ0 ((bN.coord j (h.hom m)) • e0)) • bN j = _
          rw [map_smul, hφe0, smul_eq_mul, mul_one, Module.Basis.coord_apply]
        simp_rw [hterm]
        exact (bN.sum_repr (h.hom m)).symm
      have hmk0_sum : ∀ (s : Finset (Fin r)) (fs : Fin r → (M ⟶ N)),
          Ext.mk₀ (∑ j ∈ s, fs j) = ∑ j ∈ s, Ext.mk₀ (fs j) := by
        intro s fs
        classical
        induction s using Finset.induction_on with
        | empty => simp [Ext.mk₀_zero]
        | insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]
          exact Ext.mk₀_add (fs a) (∑ j ∈ s, fs j)
      have hx_mk0 : x = Ext.mk₀ h := by
        rw [← Ext.homEquiv₀_symm_apply]
        exact ((Ext.homEquiv₀ (X := M) (Y := N)).symm_apply_apply x).symm
      have hdecomp : x = ∑ j : Fin r, (aExt j).comp (gExt j) rfl := by
        rw [hx_mk0, hsum_eq, hmk0_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact (Ext.mk₀_comp_mk₀ (aHom j) (gHom j)).symm
      rw [hdecomp]
      exact AddSubgroup.sum_mem _ fun j _ => hcomp 0 0 (aExt j) (gExt j) (hgen j)
