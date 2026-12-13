import OMAStatements.S_mo_237837
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Contractible

open OMA.S_mo_237837

private noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2
private noncomputable abbrev H0 := {x : H // x ≠ 0}

private def shiftFun (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => f n

private lemma memLp_shift (x : H) : Memℓp (shiftFun x) 2 := by
  have hx : Memℓp (x : ℕ → ℂ) 2 := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at hx ⊢
  rw [← summable_nat_add_iff 1]
  simpa [shiftFun] using hx

private noncomputable def shift (x : H) : H :=
  ⟨shiftFun x, memLp_shift x⟩

private lemma shift_apply_zero (x : H) : shift x 0 = 0 := rfl

private lemma shift_apply_succ (x : H) (n : ℕ) : shift x (n + 1) = x n := rfl

private lemma shift_sub (x y : H) : shift (x - y) = shift x - shift y := by
  ext n
  cases n with
  | zero =>
    change (0 : ℂ) = shiftFun x 0 - shiftFun y 0
    simp [shiftFun]
  | succ k =>
    change x k - y k = shiftFun x (k + 1) - shiftFun y (k + 1)
    rfl

private lemma norm_shift (x : H) : ‖shift x‖ = ‖x‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  congr 1
  have hsum : Summable (fun n : ℕ => ‖shift x n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff hp).mp (lp.memℓp (shift x))
  rw [hsum.tsum_eq_zero_add]
  have h0 : ‖shift x 0‖ ^ (2 : ENNReal).toReal = 0 := by
    rw [shift_apply_zero, norm_zero]
    exact Real.zero_rpow (ne_of_gt hp)
  rw [h0, zero_add]
  rfl

private lemma continuous_shift : Continuous shift := by
  refine Isometry.continuous ?_
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← shift_sub, norm_shift]

private lemma shift_ne_zero {x : H} (hx : x ≠ 0) : shift x ≠ 0 := by
  intro h
  apply hx
  ext n
  have := congrArg (fun z : H => z (n + 1)) h
  simpa [shift_apply_succ] using this

private lemma memLp_e0 : Memℓp (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  simp only [Finset.mem_singleton] at hn
  simp [hn]

private noncomputable def e0 : H :=
  ⟨fun n => if n = 0 then 1 else 0, memLp_e0⟩

private lemma e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := congrArg (fun z : H => z 0) h
  simp [e0] at this

private lemma line1_ne_zero (t : unitInterval) (x : H0) :
    ((1 - (t : ℝ)) • x.1 + (t : ℝ) • shift x.1) ≠ 0 := by
  intro h
  by_cases h0 : (t : ℝ) = 0
  · simp [h0] at h
    exact x.2 h
  · by_cases h1 : (t : ℝ) = 1
    · simp [h1] at h
      exact shift_ne_zero x.2 h
    · have hne : (1 - (t : ℝ)) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hxzero : ∀ n : ℕ, x.1 n = 0 := by
        intro n
        induction n with
        | zero =>
          have hc := congrArg (fun z : H => z 0) h
          simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
            shift_apply_zero, smul_zero, add_zero, lp.coeFn_zero, Pi.zero_apply] at hc
          exact (smul_eq_zero.mp hc).resolve_left hne
        | succ k ih =>
          have hc := congrArg (fun z : H => z (k + 1)) h
          simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
            shift_apply_succ, ih, smul_zero, add_zero, lp.coeFn_zero, Pi.zero_apply] at hc
          exact (smul_eq_zero.mp hc).resolve_left hne
      apply x.2
      ext n
      exact hxzero n

private lemma line2_ne_zero (t : unitInterval) (x : H0) :
    ((1 - (t : ℝ)) • shift x.1 + (t : ℝ) • e0) ≠ 0 := by
  intro h
  have hc0 := congrArg (fun z : H => z 0) h
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    shift_apply_zero, smul_zero, zero_add, e0, ↓reduceIte, Complex.real_smul, mul_one,
    lp.coeFn_zero, Pi.zero_apply] at hc0
  have ht0 : (t : ℝ) = 0 := Complex.ofReal_eq_zero.mp hc0
  simp [ht0] at h
  exact shift_ne_zero x.2 h

theorem OMA.solution : type_of% @OMA.S_mo_237837.main := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨e0, e0_ne_zero⟩, ?_⟩
  let Smap : C(H0, H0) :=
    ⟨fun x => ⟨shift x.1, shift_ne_zero x.2⟩,
      Continuous.subtype_mk (continuous_shift.comp continuous_subtype_val) _⟩
  have h1 : ContinuousMap.Homotopic (ContinuousMap.id H0) Smap := by
    refine ⟨{
      toFun := fun p => ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • shift p.2.1, line1_ne_zero p.1 p.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.add ?_ ?_
        · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp continuous_snd)
        · exact (continuous_subtype_val.comp continuous_fst).smul
            (continuous_shift.comp (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun x => by ext; simp
      map_one_left := fun x => by ext; simp [Smap] }⟩
  have h2 : ContinuousMap.Homotopic Smap (ContinuousMap.const H0 ⟨e0, e0_ne_zero⟩) := by
    refine ⟨{
      toFun := fun p => ⟨(1 - (p.1 : ℝ)) • shift p.2.1 + (p.1 : ℝ) • e0, line2_ne_zero p.1 p.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.add ?_ ?_
        · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_shift.comp (continuous_subtype_val.comp continuous_snd))
        · exact (continuous_subtype_val.comp continuous_fst).smul continuous_const
      map_zero_left := fun x => by ext; simp [Smap]
      map_one_left := fun x => by ext; simp }⟩
  exact h1.trans h2
