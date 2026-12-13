import OMAStatements.S_mo_435770
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

open scoped unitInterval

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def D3 : Set E3 := {p | p 0 ^ 2 + p 1 ^ 2 < 1}

private def mkE (a b c : ℝ) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]

private lemma mkE_apply (a b c : ℝ) :
    mkE a b c 0 = a ∧ mkE a b c 1 = b ∧ mkE a b c 2 = c := ⟨rfl, rfl, rfl⟩

private lemma mkE_cont {α : Type} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => mkE (f x) (g x) (h x)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

private lemma norm_sq_E3 (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

private lemma mem_ball_E3_iff (p : E3) :
    p ∈ Metric.ball (0 : E3) 1 ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  constructor
  · intro h
    have h1 : ‖p‖ ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [norm_nonneg p]) h
    rw [norm_sq_E3 p] at h1
    linarith
  · intro h
    rw [← norm_sq_E3 p] at h
    have h1 : ‖p‖ ^ 2 < 1 ^ 2 := by linarith
    nlinarith [norm_nonneg p]

private lemma isOpen_D3 : IsOpen D3 := by
  refine isOpen_lt ?_ continuous_const
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).pow 2).add
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2)

private noncomputable def toBallFun (p : D3) : Metric.ball (0 : E3) 1 :=
  ⟨mkE (p.1 0) (p.1 1)
    (Real.sqrt (1 - p.1 0 ^ 2 - p.1 1 ^ 2) * (p.1 2 / Real.sqrt (1 + p.1 2 ^ 2))), by
    rw [mem_ball_E3_iff]
    simp only [mkE_apply]
    have hp : p.1 0 ^ 2 + p.1 1 ^ 2 < 1 := p.2
    have h1r : 0 < 1 - p.1 0 ^ 2 - p.1 1 ^ 2 := by linarith
    have h1z : 0 < 1 + p.1 2 ^ 2 := by positivity
    have hsq : (Real.sqrt (1 - p.1 0 ^ 2 - p.1 1 ^ 2) *
        (p.1 2 / Real.sqrt (1 + p.1 2 ^ 2))) ^ 2 =
        (1 - p.1 0 ^ 2 - p.1 1 ^ 2) * (p.1 2 ^ 2 / (1 + p.1 2 ^ 2)) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt h1r), Real.sq_sqrt (le_of_lt h1z)]
    rw [hsq]
    have hlt : p.1 2 ^ 2 / (1 + p.1 2 ^ 2) < 1 := by
      rw [div_lt_one h1z]
      linarith
    nlinarith⟩

private noncomputable def fromBallFun (q : Metric.ball (0 : E3) 1) : D3 :=
  ⟨mkE (q.1 0) (q.1 1)
    (q.1 2 / Real.sqrt (1 - q.1 0 ^ 2 - q.1 1 ^ 2 - q.1 2 ^ 2)), by
    change mkE _ _ _ 0 ^ 2 + mkE _ _ _ 1 ^ 2 < 1
    simp only [mkE_apply]
    have hq := (mem_ball_E3_iff q.1).mp q.2
    nlinarith [sq_nonneg (q.1 2)]⟩

private lemma homeo_D3 : Nonempty (D3 ≃ₜ Metric.ball (0 : E3) 1) := by
  refine ⟨{
    toFun := toBallFun
    invFun := fromBallFun
    left_inv := fun p => by
      apply Subtype.ext
      ext i
      fin_cases i
      · rfl
      · rfl
      · dsimp only [toBallFun, fromBallFun]
        simp only [mkE_apply]
        have hp : p.1 0 ^ 2 + p.1 1 ^ 2 < 1 := p.2
        have h1r : 0 < 1 - p.1 0 ^ 2 - p.1 1 ^ 2 := by linarith
        have h1z : 0 < 1 + p.1 2 ^ 2 := by positivity
        have hden : 1 - p.1 0 ^ 2 - p.1 1 ^ 2 -
            (Real.sqrt (1 - p.1 0 ^ 2 - p.1 1 ^ 2) *
              (p.1 2 / Real.sqrt (1 + p.1 2 ^ 2))) ^ 2 =
            (1 - p.1 0 ^ 2 - p.1 1 ^ 2) / (1 + p.1 2 ^ 2) := by
          rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt h1r), Real.sq_sqrt (le_of_lt h1z)]
          field_simp [ne_of_gt h1z]
          ring
        rw [hden, Real.sqrt_div (le_of_lt h1r)]
        have hsr : Real.sqrt (1 - p.1 0 ^ 2 - p.1 1 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1r)
        have hsz : Real.sqrt (1 + p.1 2 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1z)
        field_simp [hsr, hsz]
        rfl
    right_inv := fun q => by
      apply Subtype.ext
      ext i
      fin_cases i
      · rfl
      · rfl
      · dsimp only [toBallFun, fromBallFun]
        simp only [mkE_apply]
        have hq := (mem_ball_E3_iff q.1).mp q.2
        have h1ru : 0 < 1 - q.1 0 ^ 2 - q.1 1 ^ 2 - q.1 2 ^ 2 := by linarith
        have h1r : 0 < 1 - q.1 0 ^ 2 - q.1 1 ^ 2 := by nlinarith [sq_nonneg (q.1 2)]
        have hnum : 1 + (q.1 2 / Real.sqrt (1 - q.1 0 ^ 2 - q.1 1 ^ 2 - q.1 2 ^ 2)) ^ 2 =
            (1 - q.1 0 ^ 2 - q.1 1 ^ 2) / (1 - q.1 0 ^ 2 - q.1 1 ^ 2 - q.1 2 ^ 2) := by
          rw [div_pow, Real.sq_sqrt (le_of_lt h1ru)]
          field_simp [ne_of_gt h1ru]
          ring
        rw [hnum, Real.sqrt_div (le_of_lt h1r)]
        have hsr : Real.sqrt (1 - q.1 0 ^ 2 - q.1 1 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1r)
        have hsru : Real.sqrt (1 - q.1 0 ^ 2 - q.1 1 ^ 2 - q.1 2 ^ 2) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr h1ru)
        field_simp [hsr, hsru]
        rfl
    continuous_toFun := by
      apply Continuous.subtype_mk
      refine mkE_cont ?_ ?_ ?_
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_subtype_val
      · have hc0 : Continuous (fun p : D3 => p.1 0) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val
        have hc1 : Continuous (fun p : D3 => p.1 1) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_subtype_val
        have hc2 : Continuous (fun p : D3 => p.1 2) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val
        refine (Real.continuous_sqrt.comp ((continuous_const.sub (hc0.pow 2)).sub (hc1.pow 2))).mul ?_
        refine hc2.div (Real.continuous_sqrt.comp (continuous_const.add (hc2.pow 2))) fun p => ?_
        exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    continuous_invFun := by
      apply Continuous.subtype_mk
      refine mkE_cont ?_ ?_ ?_
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_subtype_val
      · have hc0 : Continuous (fun q : Metric.ball (0 : E3) 1 => q.1 0) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val
        have hc1 : Continuous (fun q : Metric.ball (0 : E3) 1 => q.1 1) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_subtype_val
        have hc2 : Continuous (fun q : Metric.ball (0 : E3) 1 => q.1 2) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val
        refine hc2.div (Real.continuous_sqrt.comp
          (((continuous_const.sub (hc0.pow 2)).sub (hc1.pow 2)).sub (hc2.pow 2))) fun q => ?_
        have hq := (mem_ball_E3_iff q.1).mp q.2
        exact ne_of_gt (Real.sqrt_pos.mpr (by linarith)) }⟩

private def basePt : E3 := mkE 1 0 0

private lemma basePt_mem : basePt ∈ D3ᶜ := by
  change ¬ (basePt 0 ^ 2 + basePt 1 ^ 2 < 1)
  simp only [basePt, mkE_apply]
  norm_num

private lemma isPathConnected_D3_compl : IsPathConnected D3ᶜ := by
  refine ⟨basePt, basePt_mem, fun p hp => ?_⟩
  have hp1 : 1 ≤ p 0 ^ 2 + p 1 ^ 2 := not_lt.mp hp
  let r : ℝ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  have hr1 : 1 ≤ r := by
    have : Real.sqrt 1 ≤ r := Real.sqrt_le_sqrt hp1
    simpa using this
  have hrpos : 0 < r := by linarith
  have hr2 : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by linarith)
  let u : E3 := mkE (p 0 / r) (p 1 / r) 0
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    simp only [u, mkE_apply]
    rw [div_pow, div_pow, ← add_div, ← hr2, div_self (ne_of_gt (by positivity))]
  let θ : ℝ := Complex.arg (⟨u 0, u 1⟩ : ℂ)
  have hcos : Real.cos θ = u 0 := by
    have hnorm : ‖(⟨u 0, u 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk]
      simp only [← sq, hu_sq, Real.sqrt_one]
    have hne : (⟨u 0, u 1⟩ : ℂ) ≠ 0 := by
      intro h0
      have := congrArg (fun z : ℂ => ‖z‖) h0
      rw [hnorm, norm_zero] at this
      norm_num at this
    have hc := Complex.cos_arg hne
    rw [hnorm, div_one] at hc
    exact hc
  have hsin : Real.sin θ = u 1 := by
    have hnorm : ‖(⟨u 0, u 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk]
      simp only [← sq, hu_sq, Real.sqrt_one]
    have hc := Complex.sin_arg (⟨u 0, u 1⟩ : ℂ)
    rw [hnorm, div_one] at hc
    exact hc
  have hjoin1 : JoinedIn D3ᶜ basePt u := by
    refine ⟨{
      toFun := fun t => mkE (Real.cos ((t : ℝ) * θ)) (Real.sin ((t : ℝ) * θ)) 0
      continuous_toFun := mkE_cont
        (Real.continuous_cos.comp (continuous_subtype_val.mul continuous_const))
        (Real.continuous_sin.comp (continuous_subtype_val.mul continuous_const))
        continuous_const
      source' := by ext i; fin_cases i <;> simp [basePt, mkE_apply]
      target' := by ext i; fin_cases i <;> simp [u, mkE_apply, hcos, hsin] }, fun t => ?_⟩
    change ¬ (Real.cos ((t : ℝ) * θ) ^ 2 + Real.sin ((t : ℝ) * θ) ^ 2 < 1)
    rw [Real.cos_sq_add_sin_sq]
    exact lt_irrefl 1
  have hjoin2 : JoinedIn D3ᶜ u p := by
    refine ⟨{
      toFun := fun t => mkE (((1 - (t : ℝ)) / r + (t : ℝ)) * p 0)
        (((1 - (t : ℝ)) / r + (t : ℝ)) * p 1) ((t : ℝ) * p 2)
      continuous_toFun := mkE_cont
        ((((continuous_const.sub continuous_subtype_val).div_const r).add continuous_subtype_val).mul continuous_const)
        ((((continuous_const.sub continuous_subtype_val).div_const r).add continuous_subtype_val).mul continuous_const)
        (continuous_subtype_val.mul continuous_const)
      source' := by ext i; fin_cases i <;> simp [u, mkE_apply, div_eq_mul_inv, mul_comm]
      target' := by ext i; fin_cases i <;> simp [mkE_apply] }, fun t => ?_⟩
    change ¬ ((((1 - (t : ℝ)) / r + (t : ℝ)) * p 0) ^ 2 +
      (((1 - (t : ℝ)) / r + (t : ℝ)) * p 1) ^ 2 < 1)
    have hfactor : (((1 - (t : ℝ)) / r + (t : ℝ)) * p 0) ^ 2 +
        (((1 - (t : ℝ)) / r + (t : ℝ)) * p 1) ^ 2 =
        ((1 - (t : ℝ)) + (t : ℝ) * r) ^ 2 := by
      have h1 : ((1 - (t : ℝ)) / r + (t : ℝ)) * r = (1 - (t : ℝ)) + (t : ℝ) * r := by
        field_simp [ne_of_gt hrpos]
      calc
        (((1 - (t : ℝ)) / r + (t : ℝ)) * p 0) ^ 2 +
            (((1 - (t : ℝ)) / r + (t : ℝ)) * p 1) ^ 2
            = ((1 - (t : ℝ)) / r + (t : ℝ)) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by ring
        _ = ((1 - (t : ℝ)) / r + (t : ℝ)) ^ 2 * r ^ 2 := by rw [hr2]
        _ = (((1 - (t : ℝ)) / r + (t : ℝ)) * r) ^ 2 := by ring
        _ = ((1 - (t : ℝ)) + (t : ℝ) * r) ^ 2 := by rw [h1]
    rw [hfactor]
    have hge1 : 1 ≤ (1 - (t : ℝ)) + (t : ℝ) * r := by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      nlinarith
    nlinarith
  exact hjoin1.trans hjoin2

private noncomputable def loopD3 : Path (⟨basePt, basePt_mem⟩ : (D3ᶜ : Set E3)) ⟨basePt, basePt_mem⟩ where
  toFun := fun t => ⟨mkE (Real.cos (2 * Real.pi * (t : ℝ)))
    (Real.sin (2 * Real.pi * (t : ℝ))) 0, by
    change ¬ (Real.cos (2 * Real.pi * (t : ℝ)) ^ 2 + Real.sin (2 * Real.pi * (t : ℝ)) ^ 2 < 1)
    rw [Real.cos_sq_add_sin_sq]
    exact lt_irrefl 1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact mkE_cont
      (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))
      (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
      continuous_const
  source' := by apply Subtype.ext; ext i; fin_cases i <;> simp [basePt, mkE_apply]
  target' := by apply Subtype.ext; ext i; fin_cases i <;> simp [basePt, mkE_apply]

private noncomputable def retrD3 : C((D3ᶜ : Set E3), Circle) where
  toFun := fun p =>
    let z : ℂ := (p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I
    ⟨z / ‖z‖, by
      have hp1 : 1 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 := not_lt.mp p.2
      have hz_re : z.re = p.1 0 := by simp [z]
      have hz_im : z.im = p.1 1 := by simp [z]
      have hnorm_pos : 0 < ‖z‖ := by
        rw [Complex.norm_def, Complex.normSq_apply, hz_re, hz_im]
        exact Real.sqrt_pos.mpr (by nlinarith)
      simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
        mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg z), div_self (ne_of_gt hnorm_pos)]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc0 : Continuous (fun p : (D3ᶜ : Set E3) => p.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val
    have hc1 : Continuous (fun p : (D3ᶜ : Set E3) => p.1 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_subtype_val
    have hz : Continuous (fun p : (D3ᶜ : Set E3) => (p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp hc0).add ((Complex.continuous_ofReal.comp hc1).mul continuous_const)
    refine hz.div (Complex.continuous_ofReal.comp hz.norm) fun p => ?_
    have hp1 : 1 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 := not_lt.mp p.2
    have hnorm_pos : 0 < ‖((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I)‖ := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      exact Real.sqrt_pos.mpr (by nlinarith)
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435770.main) := by
  intro hmain
  have hsub := hmain 3 le_rfl D3 isOpen_D3 homeo_D3 isPathConnected_D3_compl ⟨basePt, basePt_mem⟩
  have hqeq : (Path.Homotopic.Quotient.mk loopD3 :
      FundamentalGroup (D3ᶜ : Set E3) ⟨basePt, basePt_mem⟩) =
      Path.Homotopic.Quotient.mk (Path.refl (⟨basePt, basePt_mem⟩ : (D3ᶜ : Set E3))) :=
    @Subsingleton.elim _ hsub _ _
  have hhom : loopD3.Homotopic (Path.refl (⟨basePt, basePt_mem⟩ : (D3ᶜ : Set E3))) := by
    have hqeq' : Path.Homotopic.Quotient.mk loopD3 =
        Path.Homotopic.Quotient.mk (Path.refl (⟨basePt, basePt_mem⟩ : (D3ᶜ : Set E3))) := hqeq
    exact Path.Homotopic.Quotient.eq.mp hqeq'
  have hhomC : (retrD3.comp loopD3.toContinuousMap).HomotopicRel
      (retrD3.comp (Path.refl (⟨basePt, basePt_mem⟩ : (D3ᶜ : Set E3))).toContinuousMap) {0, 1} := by
    obtain ⟨H⟩ := hhom
    exact ⟨{
      toFun := fun p => retrD3 (H p)
      continuous_toFun := retrD3.continuous.comp H.continuous
      map_zero_left := fun t => by simp
      map_one_left := fun t => by simp
      prop' := fun t x hx => by
        rcases hx with rfl | rfl
        · simp
        · simp }⟩
  have hγ0 : retrD3.comp loopD3.toContinuousMap =
      ⟨fun t => Circle.exp (2 * Real.pi * (t : ℝ)),
        Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩ := by
    ext t
    change (((Real.cos (2 * Real.pi * (t : ℝ)) : ℂ) + (Real.sin (2 * Real.pi * (t : ℝ)) : ℂ) * Complex.I) /
      ‖(Real.cos (2 * Real.pi * (t : ℝ)) : ℂ) + (Real.sin (2 * Real.pi * (t : ℝ)) : ℂ) * Complex.I‖) =
      (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)
    have hexp : (Real.cos (2 * Real.pi * (t : ℝ)) : ℂ) +
        (Real.sin (2 * Real.pi * (t : ℝ)) : ℂ) * Complex.I =
        Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]
    rfl
  have hγ1 : retrD3.comp (Path.refl (⟨basePt, basePt_mem⟩ : (D3ᶜ : Set E3))).toContinuousMap =
      ContinuousMap.const I (1 : Circle) := by
    ext t
    change (((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) /
      ‖((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I‖ = (1 : ℂ)
    simp
  rw [hγ0, hγ1] at hhomC
  have hcov := Circle.isCoveringMap_exp
  have h0 : (⟨fun t : I => Circle.exp (2 * Real.pi * (t : ℝ)),
      Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩ : C(I, Circle)) 0 =
      Circle.exp 0 := by simp
  have h1 : (ContinuousMap.const I (1 : Circle)) 0 = Circle.exp 0 := by simp
  have hend := hcov.liftPath_apply_one_eq_of_homotopicRel hhomC 0 h0 h1
  have hlift0 : hcov.liftPath
      ⟨fun t : I => Circle.exp (2 * Real.pi * (t : ℝ)),
        Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩ 0 h0 =
      ⟨fun t : I => 2 * Real.pi * (t : ℝ), continuous_const.mul continuous_subtype_val⟩ := by
    symm
    exact (hcov.eq_liftPath_iff' h0).mpr ⟨rfl, by simp⟩
  have hlift1 : hcov.liftPath (ContinuousMap.const I (1 : Circle)) 0 h1 =
      ContinuousMap.const I (0 : ℝ) := hcov.liftPath_const h1
  rw [hlift0, hlift1] at hend
  simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, Set.Icc.coe_one, mul_one] at hend
  linarith [Real.pi_pos]
