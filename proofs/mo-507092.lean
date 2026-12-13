import OMAStatements.S_mo_507092
import Mathlib.SetTheory.Cardinal.Basic

open OMA.S_mo_507092

private noncomputable def lpReindex {ι κ : Type*} (e : ι ≃ κ) :
    lp (fun _ : ι => ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : κ => ℝ) 2 where
  toFun f := ⟨fun k => (f : ι → ℝ) (e.symm k),
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr
      (((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp f.2).comp_injective
        e.symm.injective)⟩
  invFun g := ⟨fun i => (g : κ → ℝ) (e i),
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr
      (((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp g.2).comp_injective
        e.injective)⟩
  left_inv f := by ext i; simp
  right_inv g := by ext k; simp
  map_add' f₁ f₂ := by ext k; rfl
  map_smul' c f := by ext k; rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    congr 1
    exact Equiv.tsum_eq e.symm (fun i => ‖(f : ι → ℝ) i‖ ^ (2 : ENNReal).toReal)

private noncomputable def lpEquivPiOfFinite {ι : Type*} [Finite ι] :
    lp (fun _ : ι => ℝ) 2 ≃ₗ[ℝ] (ι → ℝ) where
  toFun f := (f : ι → ℝ)
  invFun g := ⟨g,
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr
      Summable.of_finite⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_507092.main := by
  intro H _ _ _ _ V hVclosed hVinf
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have hVsep : TopologicalSpace.SeparableSpace V := inferInstance
  have hVcomp : CompleteSpace V := hVclosed.completeSpace_coe
  refine ⟨hVsep, ?_⟩
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := V)
  have hw_count : Countable w := by
    obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense V
    have hDball : ∀ x : w, ∃ d ∈ D, dist (b x) d < 1 / 2 := fun x =>
      Metric.mem_closure_iff.mp (hDdense (b x)) (1 / 2) (by norm_num)
    choose d hdD hddist using hDball
    have hd_inj : Function.Injective (fun x : w => (⟨d x, hdD x⟩ : D)) := by
      intro x y hxy
      by_contra hne
      have hd_eq : d x = d y := congrArg Subtype.val hxy
      have horth : ‖b x - b y‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, b.orthonormal.1 x, b.orthonormal.1 y,
          b.orthonormal.2 hne]
        norm_num
      have hdist_le : dist (b x) (b y) < 1 := by
        calc dist (b x) (b y) ≤ dist (b x) (d x) + dist (d x) (b y) := dist_triangle _ _ _
          _ = dist (b x) (d x) + dist (b y) (d y) := by rw [hd_eq, dist_comm (d y) (b y)]
          _ < 1 / 2 + 1 / 2 := add_lt_add (hddist x) (hddist y)
          _ = 1 := by norm_num
      rw [dist_eq_norm] at hdist_le
      nlinarith [norm_nonneg (b x - b y)]
    have : Countable D := hDcount.to_subtype
    exact hd_inj.countable
  have hw_inf : Infinite w := by
    by_contra hnotinf
    rw [not_infinite_iff_finite] at hnotinf
    have : Finite w := hnotinf
    have e : V ≃ₗ[ℝ] (w → ℝ) := b.repr.toLinearEquiv.trans lpEquivPiOfFinite
    have : FiniteDimensional ℝ V := Module.Finite.equiv e.symm
    exact hVinf this
  have heqv : Nonempty (w ≃ ℕ) := by
    have hcard : Cardinal.mk w = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 w
    have hnat : Cardinal.mk ℕ = Cardinal.aleph0 := Cardinal.mk_nat
    exact Cardinal.lift_mk_eq'.mp (by rw [hcard, hnat, Cardinal.lift_aleph0, Cardinal.lift_aleph0])
  obtain ⟨e⟩ := heqv
  exact ⟨b.repr.trans (lpReindex e)⟩
