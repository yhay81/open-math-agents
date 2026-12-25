import OMAStatements.S_mo_391351

namespace OMA.S_mo_391351_Proof

open OMA.S_mo_391351 MeasureTheory Filter Topology
open scoped ContDiff

-- Helper: inner product of Clifford multiplications
private lemma cliff_norm_eq {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (γ : Fin n → S →L[ℂ] S)
    (hanti : ∀ i j s, γ i (γ j s) + γ j (γ i s) = if i = j then (-2 : ℝ) • s else 0)
    (hskew : ∀ i s t, inner ℂ (γ i s) t = -inner ℂ s (γ i t))
    (v : EuclideanSpace ℝ (Fin n)) (s : S) :
    ‖cliff γ v s‖ = ‖v‖ * ‖s‖ := by
  have hsq : ‖cliff γ v s‖ ^ 2 = ‖v‖ ^ 2 * ‖s‖ ^ 2 := by
    have hc : ((‖cliff γ v s‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 * ‖s‖ ^ 2 : ℝ) : ℂ) := by
      have hself : inner ℂ (cliff γ v s) (cliff γ v s) = ((‖cliff γ v s‖ ^ 2 : ℝ) : ℂ) := by
        simp
      rw [← hself]
      simp only [cliff, sum_inner, inner_sum]
      -- Expand ∑ i, ∑ j, (v i * v j) * ⟪γ i s, γ j s⟫
      have hterm : ∀ i j : Fin n,
          inner ℂ ((v i : ℝ) • γ i s) ((v j : ℝ) • γ j s) =
            ((v i * v j : ℝ) : ℂ) * (-inner ℂ s (γ i (γ j s))) := by
        intro i j
        have hl : inner ℂ ((v i : ℝ) • γ i s) ((v j : ℝ) • γ j s) =
            ((v i : ℂ) * (v j : ℂ)) * inner ℂ (γ i s) (γ j s) := by
          rw [show (v i : ℝ) • γ i s = (v i : ℂ) • γ i s from rfl,
              show (v j : ℝ) • γ j s = (v j : ℂ) • γ j s from rfl,
              inner_smul_left, inner_smul_right]
          simp [mul_assoc]
        rw [hl, hskew i s (γ j s)]
        push_cast; ring
      simp_rw [hterm]
      -- Symmetrize (i, j) with (j, i)
      have hsym : 2 * ∑ i : Fin n, ∑ j : Fin n, ((v i * v j : ℝ) : ℂ) * (-inner ℂ s (γ i (γ j s))) =
          ∑ i : Fin n, ∑ j : Fin n,
            ((v i * v j : ℝ) : ℂ) * (-inner ℂ s (γ i (γ j s) + γ j (γ i s))) := by
        rw [two_mul]
        have hswap : ∑ i : Fin n, ∑ j : Fin n, ((v i * v j : ℝ) : ℂ) * (-inner ℂ s (γ i (γ j s))) =
            ∑ i : Fin n, ∑ j : Fin n, ((v i * v j : ℝ) : ℂ) * (-inner ℂ s (γ j (γ i s))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          congr 1; push_cast; ring
        conv_lhs => arg 2; rw [hswap]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_add_right]
        ring
      have hrhs : ∑ i : Fin n, ∑ j : Fin n,
          ((v i * v j : ℝ) : ℂ) * (-inner ℂ s (γ i (γ j s) + γ j (γ i s))) =
          2 * ((‖v‖ ^ 2 * ‖s‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : ∀ i j : Fin n,
            ((v i * v j : ℝ) : ℂ) * (-inner ℂ s (γ i (γ j s) + γ j (γ i s))) =
              if i = j then 2 * ((v i ^ 2 * ‖s‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro i j
          rw [hanti i j s]
          by_cases hij : i = j
          · subst hij
            simp only [ite_true]
            rw [show (-2 : ℝ) • s = ((-2 : ℝ) : ℂ) • s from (Complex.coe_smul (-2 : ℝ) s).symm,
                inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) s]
            simp; ring
          · simp [hij]
        simp_rw [h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [← Finset.mul_sum]
        congr 1
        have hv : ‖v‖ ^ 2 = ∑ i : Fin n, v i ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs]
        rw [hv, Finset.sum_mul]
        push_cast; rfl
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      rw [Finset.sum_comm]
      exact mul_left_cancel₀ h2 (hsym.trans hrhs)
    exact Complex.ofReal_injective hc
  have h1 : 0 ≤ ‖cliff γ v s‖ := norm_nonneg _
  have h2 : 0 ≤ ‖v‖ * ‖s‖ := by positivity
  nlinarith

-- Part (1): D^2 ψ = -Δ ψ
private lemma part1 {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (γ : Fin n → S →L[ℂ] S)
    (hanti : ∀ i j s, γ i (γ j s) + γ j (γ i s) = if i = j then (-2 : ℝ) • s else 0)
    (ψ : EuclideanSpace ℝ (Fin n) → S) (hψ : ContDiff ℝ 2 ψ) (z : EuclideanSpace ℝ (Fin n)) :
    dirac γ (dirac γ ψ) z = -Laplacian.laplacian ψ z := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  have hfd_d : ∀ i : Fin n,
      fderiv ℝ (dirac γ ψ) z (e i) =
        ∑ j : Fin n, γ j (fderiv ℝ (fderiv ℝ ψ) z (e i) (e j)) := by
    intro i
    have hdiff_j : ∀ j : Fin n, DifferentiableAt ℝ (fun y => γ j (fderiv ℝ ψ y (e j))) z := by
      intro j
      have h1 : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
        (hψ.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ ψ y (e j)) z :=
        h1.clm_apply (differentiableAt_const (e j))
      exact ((γ j).restrictScalars ℝ).differentiableAt.comp z h2
    have hsum : HasFDerivAt (dirac γ ψ)
        (∑ j : Fin n, ((γ j).restrictScalars ℝ).comp
          ((fderiv ℝ (fderiv ℝ ψ) z).flip (e j))) z := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have h1 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) z) z :=
        ((hψ.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have h2 : HasFDerivAt (fun y => fderiv ℝ ψ y (e j))
          ((fderiv ℝ (fderiv ℝ ψ) z).flip (e j)) z := by
        simpa using h1.clm_apply (hasFDerivAt_const (e j) z)
      exact ((γ j).restrictScalars ℝ).hasFDerivAt.comp z h2
    rw [hsum.fderiv]
    simp
  have hsymm : ∀ i j : Fin n,
      fderiv ℝ (fderiv ℝ ψ) z (e i) (e j) = fderiv ℝ (fderiv ℝ ψ) z (e j) (e i) := by
    intro i j
    exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (e i) (e j)
  calc dirac γ (dirac γ ψ) z
      = ∑ i : Fin n, ∑ j : Fin n, γ i (γ j (fderiv ℝ (fderiv ℝ ψ) z (e i) (e j))) := by
        unfold dirac
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := hfd_d i
        unfold dirac at hi
        rw [show EuclideanSpace.single i (1 : ℝ) = e i from rfl, hi, map_sum]
    _ = ((2 : ℝ)⁻¹ : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
          (γ i (γ j (fderiv ℝ (fderiv ℝ ψ) z (e i) (e j))) +
           γ j (γ i (fderiv ℝ (fderiv ℝ ψ) z (e i) (e j)))) := by
        have hswap : ∑ i : Fin n, ∑ j : Fin n, γ i (γ j (fderiv ℝ (fderiv ℝ ψ) z (e i) (e j))) =
            ∑ i : Fin n, ∑ j : Fin n, γ j (γ i (fderiv ℝ (fderiv ℝ ψ) z (e i) (e j))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hsymm j i]
        have hadd : ∑ i : Fin n, ∑ j : Fin n,
            (γ i (γ j (fderiv ℝ (fderiv ℝ ψ) z (e i) (e j))) +
             γ j (γ i (fderiv ℝ (fderiv ℝ ψ) z (e i) (e j)))) =
            (2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, γ i (γ j (fderiv ℝ (fderiv ℝ ψ) z (e i) (e j))) := by
          simp_rw [Finset.sum_add_distrib]
          rw [← hswap, two_smul]
        rw [hadd, smul_smul]; norm_num
    _ = ((2 : ℝ)⁻¹ : ℝ) • ∑ i : Fin n, (-2 : ℝ) • fderiv ℝ (fderiv ℝ ψ) z (e i) (e i) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [hanti]
        simp
    _ = -∑ i : Fin n, fderiv ℝ (fderiv ℝ ψ) z (e i) (e i) := by
        rw [← Finset.smul_sum, smul_smul]; norm_num
    _ = -Laplacian.laplacian ψ z := by
        congr 1
        have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
          ψ (EuclideanSpace.basisFun (Fin n) ℝ)) z
        rw [hlap]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [iteratedFDeriv_two_apply]
        simp [e, EuclideanSpace.basisFun_apply]

-- Part (2a): [D, f] ψ = cliff (grad f) ψ
private lemma part2a {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (γ : Fin n → S →L[ℂ] S) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → S) (z : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f z) (hψ : DifferentiableAt ℝ ψ z) :
    comm γ f ψ z = cliff γ (gradient f z) (ψ z) := by
  have hprod : fderiv ℝ (fun y => f y • ψ y) z =
      f z • fderiv ℝ ψ z + (fderiv ℝ f z).smulRight (ψ z) :=
    (hf.hasFDerivAt.smul hψ.hasFDerivAt).fderiv
  simp only [OMA.S_mo_391351.comm, dirac, cliff, hprod, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, γ i (f z • (fderiv ℝ ψ z) (EuclideanSpace.single i 1)) =
      f z • ∑ i : Fin n, γ i ((fderiv ℝ ψ z) (EuclideanSpace.single i 1)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (γ i).restrictScalars ℝ |>.map_smul (f z) _
  rw [h1, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgrad : gradient f z i = fderiv ℝ f z (EuclideanSpace.single i 1) := by
    have hg := inner_gradient_left (𝕜 := ℝ) (f := f) (x := z) (y := EuclideanSpace.single i (1 : ℝ))
    rw [EuclideanSpace.inner_single_right] at hg
    simpa using hg
  rw [← hgrad]
  exact ((γ i).restrictScalars ℝ).map_smul (gradient f z i) (ψ z)

-- Part (3): Connes distance formula on flat ℝ^n
private lemma part3 {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Nontrivial S] (γ : Fin n → S →L[ℂ] S)
    (hanti : ∀ i j s, γ i (γ j s) + γ j (γ i s) = if i = j then (-2 : ℝ) • s else 0)
    (hskew : ∀ i s t, inner ℂ (γ i s) t = -inner ℂ s (γ i t))
    (x y : EuclideanSpace ℝ (Fin n)) :
    IsGreatest {r | ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f ∧ Contr γ f ∧
      r = |f x - f y|} (dist x y) := by
  have hnorm_cliff : ∀ v s, ‖cliff γ v s‖ = ‖v‖ * ‖s‖ := cliff_norm_eq γ hanti hskew
  constructor
  · -- Attained at linear function f z = ⟪e, z⟫
    by_cases hxy : x = y
    · subst hxy
      refine ⟨fun _ => 0, contDiff_const, ?_, by simp⟩
      intro ψ _ _
      have h0 : ∀ z, OMA.S_mo_391351.comm γ (fun _ => 0) ψ z = 0 := fun z => by
        simp [OMA.S_mo_391351.comm, dirac]
      simp_rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero]
      exact integral_nonneg fun _ => by positivity
    · let e : EuclideanSpace ℝ (Fin n) := (‖x - y‖)⁻¹ • (x - y)
      have hne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
      have he_norm : ‖e‖ = 1 := by
        simp [e, norm_smul, hne]
      let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z => inner ℝ e z
      refine ⟨f, (innerSL ℝ e).contDiff, ?_, ?_⟩
      · intro ψ hψ hcs
        have heq : ∀ z, ‖OMA.S_mo_391351.comm γ f ψ z‖ ^ 2 = ‖ψ z‖ ^ 2 := by
          intro z
          have hfd : HasFDerivAt f (innerSL ℝ e) z := (innerSL ℝ e).hasFDerivAt
          have hgr : gradient f z = e := by
            apply ext_inner_right ℝ
            intro w
            rw [inner_gradient_left, hfd.fderiv]
            rfl
          rw [part2a γ f ψ z hfd.differentiableAt (hψ.differentiable (by simp) z),
              hgr, hnorm_cliff, he_norm, one_mul]
        simp_rw [heq]
        exact le_rfl
      · rw [dist_eq_norm]
        have : f x - f y = ‖x - y‖ := by
          change inner ℝ e x - inner ℝ e y = ‖x - y‖
          rw [← inner_sub_right]
          simp only [e, real_inner_smul_left, real_inner_self_eq_norm_sq]
          field_simp
        rw [this, abs_of_nonneg (norm_nonneg _)]
  · -- Upper bound: Contr γ f → ∀ z, ‖gradient f z‖ ≤ 1 → |f x - f y| ≤ dist x y
    rintro r ⟨f, hf, hcontr, rfl⟩
    have hgrad_le : ∀ z, ‖gradient f z‖ ≤ 1 := by
      intro z
      by_contra hgt
      push Not at hgt
      have hcont_g : Continuous (fun w => ‖gradient f w‖) := by
        have hfd_c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
        have hg_c : Continuous (gradient f) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hfd_c
        exact continuous_norm.comp hg_c
      obtain ⟨c, hc1, hcg⟩ := exists_between hgt
      have hopen : IsOpen {w | c < ‖gradient f w‖} := isOpen_lt continuous_const hcont_g
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen z hcg
      -- Smooth compactly supported bump function supported in ball z δ
      let bump : ContDiffBump z := ⟨δ / 2, δ, by positivity, by linarith⟩
      obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
      let ψ : EuclideanSpace ℝ (Fin n) → S := fun w => (bump w : ℝ) • s₀
      have hψ_cd : ContDiff ℝ ∞ ψ := (bump.contDiff (n := (⊤ : ℕ∞))).smul contDiff_const
      have hψ_cs : HasCompactSupport ψ :=
        HasCompactSupport.of_support_subset_isCompact bump.hasCompactSupport (by
          intro w hw
          refine subset_tsupport _ ?_
          intro hb
          exact hw (by simp [ψ, hb]))
      have hle := hcontr ψ hψ_cd hψ_cs
      have hpt : ∀ w, c ^ 2 * ‖ψ w‖ ^ 2 ≤ ‖OMA.S_mo_391351.comm γ f ψ w‖ ^ 2 := by
        intro w
        rw [part2a γ f ψ w (hf.differentiable (by simp) w) (hψ_cd.differentiable (by simp) w),
            hnorm_cliff, mul_pow]
        by_cases hw : w ∈ Metric.ball z δ
        · have hcw : c < ‖gradient f w‖ := hball hw
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        · have hbw : bump w = 0 := by
            apply bump.zero_of_le_dist
            exact le_of_not_gt fun hlt => hw (Metric.mem_ball.mpr hlt)
          simp [ψ, hbw]
      have hcs_sq : HasCompactSupport (fun w => ‖ψ w‖ ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact hψ_cs fun w hw => by
          refine subset_tsupport _ ?_
          intro h0; exact hw (by simp [h0])
      have hint_rhs : Integrable (fun w => ‖ψ w‖ ^ 2) volume :=
        ((continuous_norm.comp hψ_cd.continuous).pow 2).integrable_of_hasCompactSupport hcs_sq
      have hcomm_eq : (fun w => ‖OMA.S_mo_391351.comm γ f ψ w‖ ^ 2) =
          fun w => ‖gradient f w‖ ^ 2 * ‖ψ w‖ ^ 2 := by
        funext w
        rw [part2a γ f ψ w (hf.differentiable (by simp) w) (hψ_cd.differentiable (by simp) w),
            hnorm_cliff, mul_pow]
      have hint_lhs : Integrable (fun w => ‖OMA.S_mo_391351.comm γ f ψ w‖ ^ 2) volume := by
        rw [hcomm_eq]
        exact ((hcont_g.pow 2).mul ((continuous_norm.comp hψ_cd.continuous).pow 2)).integrable_of_hasCompactSupport
          hcs_sq.mul_left
      have hpos : 0 < ∫ w, ‖ψ w‖ ^ 2 := by
        have hbz : bump z = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
        have hcont_b : Continuous (fun w => ‖ψ w‖ ^ 2) := (continuous_norm.comp hψ_cd.continuous).pow 2
        have hpos_z : 0 < ‖ψ z‖ ^ 2 := by
          simp [ψ, hbz, norm_pos_iff.mpr hs₀]
        have hopen_p : IsOpen {w | ‖ψ z‖ ^ 2 / 2 < ‖ψ w‖ ^ 2} := isOpen_lt continuous_const hcont_b
        obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hopen_p z
          (show ‖ψ z‖ ^ 2 / 2 < ‖ψ z‖ ^ 2 by linarith)
        have hball_pos : 0 < volume.real (Metric.ball z ε) :=
          ENNReal.toReal_pos (Metric.measure_ball_pos volume z hε).ne'
            (measure_ball_lt_top.ne)
        have hlow : (‖ψ z‖ ^ 2 / 2) * volume.real (Metric.ball z ε) ≤ ∫ w, ‖ψ w‖ ^ 2 := by
          have hstep1 : ∫ _w in Metric.ball z ε, (‖ψ z‖ ^ 2 / 2) ≤ ∫ w in Metric.ball z ε, ‖ψ w‖ ^ 2 :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
              hint_rhs.integrableOn measurableSet_ball fun w hw => (hε_sub hw).le
          have hstep2 : ∫ w in Metric.ball z ε, ‖ψ w‖ ^ 2 ≤ ∫ w, ‖ψ w‖ ^ 2 :=
            setIntegral_le_integral hint_rhs (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          have hconst : ∫ _w in Metric.ball z ε, (‖ψ z‖ ^ 2 / 2) =
              (‖ψ z‖ ^ 2 / 2) * volume.real (Metric.ball z ε) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
          exact hconst ▸ hstep1.trans hstep2
        exact lt_of_lt_of_le (mul_pos (by linarith) hball_pos) hlow
      have hmul_le : c ^ 2 * ∫ w, ‖ψ w‖ ^ 2 ≤ ∫ w, ‖OMA.S_mo_391351.comm γ f ψ w‖ ^ 2 := by
        rw [← integral_const_mul]
        exact integral_mono (hint_rhs.const_mul _) hint_lhs hpt
      have : c ^ 2 * ∫ w, ‖ψ w‖ ^ 2 ≤ ∫ w, ‖ψ w‖ ^ 2 := hmul_le.trans hle
      have hc2 : 1 < c ^ 2 := by nlinarith
      nlinarith
    have hfd_le : ∀ z, ‖fderiv ℝ f z‖ ≤ 1 := by
      intro z
      have h := hgrad_le z
      rw [show ‖fderiv ℝ f z‖ = ‖gradient f z‖ by
        change ‖fderiv ℝ f z‖ = ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f z)‖
        exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _).symm]
      exact h
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
      (fun z _ => hf.differentiable (by simp) z) (fun z _ => hfd_le z) convex_univ
      (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs, dist_eq_norm, one_mul] using hmv

-- Part (4): two-point space distance formula
private lemma part4 (m : ℂ) (hm : m ≠ 0) :
    IsGreatest {r | ∃ a : Fin 2 → ℂ, (∀ v, ‖D2 m (mul2 a v) - mul2 a (D2 m v)‖ ≤ ‖v‖) ∧
      r = ‖a 0 - a 1‖} (1 / ‖m‖) := by
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hcomm : ∀ (a : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2)),
      ‖D2 m (mul2 a v) - mul2 a (D2 m v)‖ = ‖m‖ * ‖a 0 - a 1‖ * ‖v‖ := by
    intro a v
    have hsq : ‖D2 m (mul2 a v) - mul2 a (D2 m v)‖ ^ 2 = (‖m‖ * ‖a 0 - a 1‖ * ‖v‖) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, D2, mul2]
      have h0 : ‖(starRingEnd ℂ) m * (a 1 * v 1) - a 0 * ((starRingEnd ℂ) m * v 1)‖ =
          ‖m‖ * ‖a 0 - a 1‖ * ‖v 1‖ := by
        have : (starRingEnd ℂ) m * (a 1 * v 1) - a 0 * ((starRingEnd ℂ) m * v 1) =
            -((starRingEnd ℂ) m * (a 0 - a 1) * v 1) := by ring
        rw [this, norm_neg, norm_mul, norm_mul, Complex.norm_conj]
      have h1 : ‖m * (a 0 * v 0) - a 1 * (m * v 0)‖ = ‖m‖ * ‖a 0 - a 1‖ * ‖v 0‖ := by
        have : m * (a 0 * v 0) - a 1 * (m * v 0) = m * (a 0 - a 1) * v 0 := by ring
        rw [this, norm_mul, norm_mul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h0, h1]
      have hv_sq : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq v, Fin.sum_univ_two]
      rw [mul_pow (‖m‖ * ‖a 0 - a 1‖) ‖v‖ 2, hv_sq]
      ring
    nlinarith [norm_nonneg (D2 m (mul2 a v) - mul2 a (D2 m v)),
      mul_nonneg (mul_nonneg hm_pos.le (norm_nonneg (a 0 - a 1))) (norm_nonneg v)]
  constructor
  · refine ⟨![((1 / ‖m‖ : ℝ) : ℂ), 0], ?_, ?_⟩
    · intro v
      rw [hcomm]
      have : ‖((1 / ‖m‖ : ℝ) : ℂ) - 0‖ = 1 / ‖m‖ := by
        rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, this]
      have : ‖m‖ * (1 / ‖m‖) = 1 := by field_simp
      rw [this, one_mul]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Complex.norm_real]
      rw [Real.norm_of_nonneg (by positivity)]
  · rintro r ⟨a, hle, rfl⟩
    let v : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
    have hv : ‖v‖ = 1 := by
      have hv2 : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v]
      nlinarith [norm_nonneg v]
    have h := hle v
    rw [hcomm, hv, mul_one] at h
    rw [le_div_iff₀ hm_pos]
    linarith

end OMA.S_mo_391351_Proof

theorem OMA.solution : type_of% @OMA.S_mo_391351.main := by
  refine ⟨?_, OMA.S_mo_391351_Proof.part4⟩
  intro n S _ _ _ _ γ hanti hskew
  exact ⟨OMA.S_mo_391351_Proof.part1 γ hanti,
    OMA.S_mo_391351_Proof.part2a γ,
    OMA.S_mo_391351_Proof.cliff_norm_eq γ hanti hskew,
    OMA.S_mo_391351_Proof.part3 γ hanti hskew⟩
