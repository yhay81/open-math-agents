import OMAStatements.S_mo_464419
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Homotopy.Contractible

open OMA.S_mo_464419

noncomputable section

private abbrev H := lp (fun _ : ℕ => ℝ) 2
private abbrev S := Metric.sphere (0 : H) 1

private def shiftFun (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

private lemma shiftFun_memℓp (x : H) : Memℓp (shiftFun x) 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hx : Summable (fun n : ℕ => ‖(x : ℕ → ℝ) n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff hp).1 (lp.memℓp x)
  refine memℓp_gen ?_
  rw [← summable_nat_add_iff 1]
  simpa [shiftFun] using hx

private def shift (x : H) : H := ⟨shiftFun x, shiftFun_memℓp x⟩

private lemma shift_apply_zero (x : H) : (shift x : ℕ → ℝ) 0 = 0 := rfl

private lemma shift_apply_succ (x : H) (n : ℕ) : (shift x : ℕ → ℝ) (n + 1) = (x : ℕ → ℝ) n := rfl

private lemma shift_sub (x y : H) : shift (x - y) = shift x - shift y := by
  ext n
  cases n with
  | zero => simp [shift_apply_zero]
  | succ k => simp [shift_apply_succ]

private lemma norm_shift (x : H) : ‖shift x‖ = ‖x‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  congr 1
  have hs : Summable (fun n : ℕ => ‖(shift x : ℕ → ℝ) n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff hp).1 (lp.memℓp (shift x))
  rw [hs.tsum_eq_zero_add]
  simp [shift_apply_zero, shift_apply_succ]

private lemma continuous_shift : Continuous shift := by
  refine (isometry_iff_dist_eq.2 ?_).continuous
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← shift_sub, norm_shift]

private def e0 : H := lp.single 2 0 (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0, lp.norm_single]

private lemma e0_apply_zero : (e0 : ℕ → ℝ) 0 = 1 := by
  simp [e0, lp.single_apply]

private lemma mem_S_iff (x : H) : x ∈ S ↔ ‖x‖ = 1 := by
  simp [S]

private lemma lp_add_apply (a b : H) (n : ℕ) :
    ((a + b : H) : ℕ → ℝ) n = (a : ℕ → ℝ) n + (b : ℕ → ℝ) n := rfl

private lemma lp_smul_apply (c : ℝ) (a : H) (n : ℕ) :
    ((c • a : H) : ℕ → ℝ) n = c * (a : ℕ → ℝ) n := rfl

private def v1 (t : unitInterval) (x : S) : H :=
  (1 - (t : ℝ)) • x.1 + (t : ℝ) • shift x.1

private lemma v1_ne_zero (t : unitInterval) (x : S) : v1 t x ≠ 0 := by
  intro h
  have hx1 : ‖x.1‖ = 1 := (mem_S_iff x.1).1 x.2
  by_cases ht0 : (t : ℝ) = 0
  · have : x.1 = 0 := by simpa [v1, ht0] using h
    simp [this] at hx1
  · by_cases ht1 : (t : ℝ) = 1
    · have : shift x.1 = 0 := by simpa [v1, ht1] using h
      have hns := norm_shift x.1
      rw [this, norm_zero] at hns
      linarith
    · have h1t : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.2 (Ne.symm ht1)
      have hcoord : ∀ n : ℕ, (x.1 : ℕ → ℝ) n = 0 := by
        intro n
        induction n with
        | zero =>
          have h0 := congrArg (fun f : H => (f : ℕ → ℝ) 0) h
          change ((v1 t x : H) : ℕ → ℝ) 0 = 0 at h0
          rw [v1, lp_add_apply, lp_smul_apply, lp_smul_apply, shift_apply_zero] at h0
          simp only [mul_zero, add_zero, mul_eq_zero] at h0
          exact h0.resolve_left h1t
        | succ k ih =>
          have hk := congrArg (fun f : H => (f : ℕ → ℝ) (k + 1)) h
          change ((v1 t x : H) : ℕ → ℝ) (k + 1) = 0 at hk
          rw [v1, lp_add_apply, lp_smul_apply, lp_smul_apply, shift_apply_succ, ih] at hk
          simp only [mul_zero, add_zero, mul_eq_zero] at hk
          exact hk.resolve_left h1t
      have hx0 : x.1 = 0 := by ext n; exact hcoord n
      simp [hx0] at hx1

private def v2 (t : unitInterval) (x : S) : H :=
  (1 - (t : ℝ)) • shift x.1 + (t : ℝ) • e0

private lemma v2_ne_zero (t : unitInterval) (x : S) : v2 t x ≠ 0 := by
  intro h
  have hx1 : ‖x.1‖ = 1 := (mem_S_iff x.1).1 x.2
  by_cases ht0 : (t : ℝ) = 0
  · have : shift x.1 = 0 := by simpa [v2, ht0] using h
    have hns := norm_shift x.1
    rw [this, norm_zero] at hns
    linarith
  · have h0 := congrArg (fun f : H => (f : ℕ → ℝ) 0) h
    change ((v2 t x : H) : ℕ → ℝ) 0 = 0 at h0
    rw [v2, lp_add_apply, lp_smul_apply, lp_smul_apply, shift_apply_zero, e0_apply_zero] at h0
    simp only [mul_zero, zero_add, mul_one] at h0
    exact ht0 h0

private lemma norm_inv_smul_eq_one {u : H} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]

private def shiftS : C(S, S) :=
  ⟨fun x => ⟨shift x.1, (mem_S_iff _).2 (by rw [norm_shift]; exact (mem_S_iff _).1 x.2)⟩,
   (continuous_shift.comp continuous_subtype_val).subtype_mk _⟩

private def e0S : S := ⟨e0, (mem_S_iff _).2 norm_e0⟩

private def H1 : ContinuousMap.Homotopy (ContinuousMap.id S) shiftS where
  toFun p := ⟨‖v1 p.1 p.2‖⁻¹ • v1 p.1 p.2, (mem_S_iff _).2 (norm_inv_smul_eq_one (v1_ne_zero p.1 p.2))⟩
  continuous_toFun := by
    have hv : Continuous (fun p : unitInterval × S => v1 p.1 p.2) := by
      unfold v1
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_shift.comp (continuous_subtype_val.comp continuous_snd)))
    refine Continuous.subtype_mk ?_ _
    exact ((hv.norm.inv₀ fun p => norm_ne_zero_iff.2 (v1_ne_zero p.1 p.2)).smul hv)
  map_zero_left x := by
    ext1
    have hx1 : ‖x.1‖ = 1 := (mem_S_iff x.1).1 x.2
    simp [v1, hx1]
  map_one_left x := by
    ext1
    have hx1 : ‖x.1‖ = 1 := (mem_S_iff x.1).1 x.2
    simp [v1, shiftS, norm_shift, hx1]

private def H2 : ContinuousMap.Homotopy shiftS (ContinuousMap.const S e0S) where
  toFun p := ⟨‖v2 p.1 p.2‖⁻¹ • v2 p.1 p.2, (mem_S_iff _).2 (norm_inv_smul_eq_one (v2_ne_zero p.1 p.2))⟩
  continuous_toFun := by
    have hv : Continuous (fun p : unitInterval × S => v2 p.1 p.2) := by
      unfold v2
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_shift.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    refine Continuous.subtype_mk ?_ _
    exact ((hv.norm.inv₀ fun p => norm_ne_zero_iff.2 (v2_ne_zero p.1 p.2)).smul hv)
  map_zero_left x := by
    ext1
    have hx1 : ‖x.1‖ = 1 := (mem_S_iff x.1).1 x.2
    simp [v2, shiftS, norm_shift, hx1]
  map_one_left x := by
    ext1
    simp [v2, e0S, norm_e0]

end

theorem OMA.solution : type_of% @OMA.S_mo_464419.main :=
  ⟨⟨{ toFun := ContinuousMap.const S ()
      invFun := ContinuousMap.const Unit e0S
      left_inv := ⟨(H1.trans H2).symm⟩
      right_inv := by
        have h : (ContinuousMap.const S ()).comp (ContinuousMap.const Unit e0S) = ContinuousMap.id Unit := by
          ext
        rw [h] }⟩⟩
