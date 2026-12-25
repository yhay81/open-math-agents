import OMAStatements.S_mo_256759
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace MO256759

private abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

private noncomputable def div' {d : ℕ} (u : E d → E d) (x : E d) : ℝ :=
  ∑ i, (fderiv ℝ u x (EuclideanSpace.single i 1)) i

private def IsTest' {d : ℕ} (Λ : Set (E d)) (u : E d → E d) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ Λ ∧ ∀ x, div' u x = 0

private noncomputable def F' {d : ℕ} (u w : E d → E d) : ℝ :=
  -∫ x, inner ℝ (u x) (fderiv ℝ w x (u x))

private noncomputable def norm4' {d : ℕ} (u : E d → E d) : ℝ :=
  (eLpNorm u 4 volume).toReal

private noncomputable def gradNorm' {d : ℕ} (w : E d → E d) : ℝ :=
  (eLpNorm (fderiv ℝ w) 2 volume).toReal

private noncomputable def cut' {d : ℕ} (R : ℝ) (u : E d → E d) : E d → E d :=
  (if norm4' u ≤ R then 1 else R / norm4' u) • u

private lemma integral_partial_eq_zero {d : ℕ} (g : E d → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hcs : HasCompactSupport g) (i : Fin d) :
    ∫ x : E d, fderiv ℝ g x (EuclideanSpace.single i 1) = 0 := by
  let mp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let e : E d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let g' : (Fin d → ℝ) → ℝ := g ∘ e.symm
  have hfg : ∀ x : E d, fderiv ℝ g x (EuclideanSpace.single i 1) =
      fderiv ℝ g' (e x) (Pi.single i 1) := by
    intro x
    have hcomp : g = g' ∘ e := by ext y; simp [g']
    have hd1 : DifferentiableAt ℝ g' (e x) :=
      ((hg.comp e.symm.contDiff).differentiable (by simp)) (e x)
    have hd2 : HasFDerivAt e (e : E d →L[ℝ] (Fin d → ℝ)) x := e.hasFDerivAt
    have hfd := hd1.hasFDerivAt.comp x hd2
    rw [hcomp, hfd.fderiv, ContinuousLinearMap.comp_apply]
    congr 1
  simp_rw [hfg]
  have he_eq : (∫ x : E d, fderiv ℝ g' (e x) (Pi.single i 1)) =
      ∫ y : Fin d → ℝ, fderiv ℝ g' y (Pi.single i 1) :=
    mp1.integral_comp' (g := fun y : Fin d → ℝ => fderiv ℝ g' y (Pi.single i 1))
  rw [he_eq]
  have hg'_diff : ContDiff ℝ (⊤ : ℕ∞) g' := hg.comp e.symm.contDiff
  have hg'_cs : HasCompactSupport g' := by
    refine hcs.comp_homeomorph e.symm.toHomeomorph
  have hfd_cont : Continuous (fun y : Fin d → ℝ => fderiv ℝ g' y (Pi.single i 1)) :=
    (hg'_diff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfd_cs : HasCompactSupport (fun y : Fin d → ℝ => fderiv ℝ g' y (Pi.single i 1)) := by
    refine HasCompactSupport.of_support_subset_isCompact hg'_cs.isCompact fun y hy => ?_
    by_contra hy_nmem
    have hnot : y ∉ tsupport g' := hy_nmem
    have hzero : g' =ᶠ[nhds y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd0 : fderiv ℝ g' y = 0 := by rw [hzero.fderiv_eq]; simp
    exact hy (by simp [hfd0])
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let mp2 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    let pe := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    rw [← mp2.symm.integral_comp' (g := fun y : Fin (n + 1) → ℝ => fderiv ℝ g' y (Pi.single i 1))]
    have hint : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        fderiv ℝ g' (Fin.insertNth i p.1 p.2) (Pi.single i 1)) (volume.prod volume) :=
      mp2.symm.integrable_comp_of_integrable (hfd_cont.integrable_of_hasCompactSupport hfd_cs)
    change ∫ p : ℝ × (Fin n → ℝ), fderiv ℝ g' (Fin.insertNth i p.1 p.2) (Pi.single i 1) ∂(volume.prod volume) = 0
    rw [integral_prod_symm _ hint]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
    let φ : ℝ → ℝ := fun t => g' (Fin.insertNth i t z)
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (fderiv ℝ g' (Fin.insertNth i t z) (Pi.single i 1)) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ => Fin.insertNth (α := fun _ => ℝ) i s z)
          (Pi.single i 1) t := by
        refine hasDerivAt_pi.mpr fun j => ?_
        by_cases hj : j = i
        · subst hj
          have h1 : (fun s : ℝ => Fin.insertNth (α := fun _ => ℝ) j s z j) = id := by
            ext s; simp [Fin.insertNth_apply_same]
          have h2 : (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) j = 1 := Pi.single_eq_same _ _
          rw [h1, h2]
          exact hasDerivAt_id' t
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simpa [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne hj] using
            hasDerivAt_const t (z k)
      have hgd : HasFDerivAt g' (fderiv ℝ g' (Fin.insertNth i t z)) (Fin.insertNth i t z) :=
        ((hg'_diff.differentiable (by simp)) _).hasFDerivAt
      exact hgd.comp_hasDerivAt t hlin
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin (n + 1) → ℝ) |>.mp
      hg'_cs.isCompact.isBounded
    have hφ_zero : ∀ t : ℝ, |t| > R → φ t = 0 := by
      intro t ht
      by_contra hne
      have hmem : Fin.insertNth (α := fun _ => ℝ) i t z ∈ tsupport g' :=
        subset_tsupport g' (Function.mem_support.mpr hne)
      have hball := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      have hle : ‖t‖ ≤ ‖Fin.insertNth (α := fun _ => ℝ) i t z‖ := by
        simpa [Fin.insertNth_apply_same] using
          norm_le_pi_norm (Fin.insertNth (α := fun _ => ℝ) i t z) i
      rw [Real.norm_eq_abs] at hle
      linarith
    have hR0 : 0 ≤ max R 0 := le_max_right R 0
    have hφ_int : Integrable (fun t : ℝ => fderiv ℝ g' (Fin.insertNth i t z) (Pi.single i 1)) := by
      have hcont : Continuous (fun t : ℝ => fderiv ℝ g' (Fin.insertNth i t z) (Pi.single i 1)) := by
        refine hfd_cont.comp (continuous_pi fun j => ?_)
        by_cases hj : j = i
        · subst hj
          convert continuous_id using 1
          ext s; exact Fin.insertNth_apply_same _ _ _
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simpa [Fin.insertNth_apply_succAbove] using continuous_const
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(max R 0 + 1)) (b := max R 0 + 1)) ?_)
      intro t ht
      by_contra hnot
      have habs : |t| > max R 0 + 1 := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : φ =ᶠ[nhds t] 0 := by
        have hopen : IsOpen {s : ℝ | |s| > R} := isOpen_lt continuous_const continuous_abs
        have hgt : R < |t| := by linarith [habs, le_max_left R 0]
        filter_upwards [hopen.mem_nhds hgt] with s hs
        exact hφ_zero s hs
      have hd0 : deriv φ t = 0 := by rw [hev.deriv_eq]; simp
      exact ht (by change fderiv ℝ g' (Fin.insertNth i t z) (Pi.single i 1) = 0; rwa [← (hφ_deriv t).deriv])
    have hsplit : ∫ t : ℝ, fderiv ℝ g' (Fin.insertNth i t z) (Pi.single i 1) =
        ∫ t in -(max R 0 + 1)..(max R 0 + 1),
          fderiv ℝ g' (Fin.insertNth i t z) (Pi.single i 1) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      have hev : φ =ᶠ[nhds t] 0 := by
        have hopen : IsOpen {s : ℝ | |s| > R} := isOpen_lt continuous_const continuous_abs
        have hgt : |t| > R := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith [le_max_left R 0]
          · rw [abs_of_pos (by linarith)]; linarith [le_max_left R 0]
        filter_upwards [hopen.mem_nhds hgt] with s hs
        exact hφ_zero s hs
      have hd0 : deriv φ t = 0 := by rw [hev.deriv_eq]; simp
      rwa [← (hφ_deriv t).deriv]
    dsimp only
    rw [hsplit, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hφ_deriv t)
      hφ_int.intervalIntegrable]
    have h1 : φ (max R 0 + 1) = 0 := hφ_zero _ (by
      rw [abs_of_pos (by linarith)]; linarith [le_max_left R 0])
    have h2 : φ (-(max R 0 + 1)) = 0 := hφ_zero _ (by
      rw [abs_of_neg (by linarith)]; linarith [le_max_left R 0])
    rw [h1, h2, sub_self]
    rfl

private lemma part1 {d : ℕ} {Λ : Set (E d)} (u w : E d → E d)
    (hu : IsTest' Λ u) (hw : IsTest' Λ w) :
    ∫ x, inner ℝ (fderiv ℝ u x (u x)) (w x) = F' u w ∧ F' u u = 0 := by
  have coord_cd : ∀ (v : E d → E d) (j : Fin d), ContDiff ℝ (⊤ : ℕ∞) v →
      ContDiff ℝ (⊤ : ℕ∞) (fun x => (v x).ofLp j) := fun v j hv =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hv
  have coord_fd : ∀ (v : E d → E d) (j : Fin d) (x : E d) (y : E d),
      ContDiff ℝ (⊤ : ℕ∞) v →
      fderiv ℝ (fun z => (v z).ofLp j) x y = (fderiv ℝ v x y).ofLp j := by
    intro v j x y hv
    have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
      ((hv.differentiable (by simp)) x).hasFDerivAt
    exact congrFun (congrArg DFunLike.coe h.fderiv) y
  have expand_inner : ∀ (a b : E d → E d) (x : E d), ContDiff ℝ (⊤ : ℕ∞) b →
      inner ℝ (a x) (fderiv ℝ b x (a x)) =
        ∑ i : Fin d, ∑ j : Fin d, (a x).ofLp i * (a x).ofLp j *
          fderiv ℝ (fun z => (b z).ofLp j) x (EuclideanSpace.single i 1) := by
    intro a b x hb
    have hlin : fderiv ℝ b x (a x) =
        ∑ i : Fin d, (a x).ofLp i • fderiv ℝ b x (EuclideanSpace.single i 1) := by
      have ha : a x = ∑ i : Fin d, (a x).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
        ext k
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      conv_lhs => rw [ha]
      simp [map_sum, map_smul]
    rw [hlin, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul]
    calc ∑ j : Fin d, (∑ i : Fin d, (a x).ofLp i * (fderiv ℝ b x (EuclideanSpace.single i 1)).ofLp j) * (a x).ofLp j
        = ∑ j : Fin d, ∑ i : Fin d, (a x).ofLp i * (a x).ofLp j *
            fderiv ℝ (fun z => (b z).ofLp j) x (EuclideanSpace.single i 1) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [coord_fd b j x _ hb]; ring
      _ = ∑ i : Fin d, ∑ j : Fin d, (a x).ofLp i * (a x).ofLp j *
            fderiv ℝ (fun z => (b z).ofLp j) x (EuclideanSpace.single i 1) := Finset.sum_comm
  have expand_inner' : ∀ (a b : E d → E d) (x : E d), ContDiff ℝ (⊤ : ℕ∞) a →
      inner ℝ (fderiv ℝ a x (a x)) (b x) =
        ∑ i : Fin d, ∑ j : Fin d, (a x).ofLp i *
          fderiv ℝ (fun z => (a z).ofLp j) x (EuclideanSpace.single i 1) * (b x).ofLp j := by
    intro a b x ha
    have hlin : fderiv ℝ a x (a x) =
        ∑ i : Fin d, (a x).ofLp i • fderiv ℝ a x (EuclideanSpace.single i 1) := by
      have ha' : a x = ∑ i : Fin d, (a x).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
        ext k
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      conv_lhs => rw [ha']
      simp [map_sum, map_smul]
    rw [hlin, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul]
    calc ∑ j : Fin d, (b x).ofLp j * (∑ i : Fin d, (a x).ofLp i * (fderiv ℝ a x (EuclideanSpace.single i 1)).ofLp j)
        = ∑ j : Fin d, ∑ i : Fin d, (a x).ofLp i *
            fderiv ℝ (fun z => (a z).ofLp j) x (EuclideanSpace.single i 1) * (b x).ofLp j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [coord_fd a j x _ ha]; ring
      _ = ∑ i : Fin d, ∑ j : Fin d, (a x).ofLp i *
            fderiv ℝ (fun z => (a z).ofLp j) x (EuclideanSpace.single i 1) * (b x).ofLp j := Finset.sum_comm
  have ibp : ∀ (a b : E d → E d), IsTest' Λ a → IsTest' Λ b →
      ∫ x, inner ℝ (fderiv ℝ a x (a x)) (b x) = F' a b := by
    intro a b ha hb
    have hcs_prod : ∀ i j : Fin d,
        HasCompactSupport (fun z : E d => (a z).ofLp i * (a z).ofLp j * (b z).ofLp j) := fun i j =>
      HasCompactSupport.of_support_subset_isCompact ha.2.1.isCompact fun x hx =>
        subset_tsupport a fun h0 => hx (by simp [h0])
    have hprod_int : ∀ i j : Fin d,
        ∫ x : E d, fderiv ℝ (fun z => (a z).ofLp i * (a z).ofLp j * (b z).ofLp j) x
          (EuclideanSpace.single i 1) = 0 := by
      intro i j
      exact integral_partial_eq_zero _
        (((coord_cd a i ha.1).mul (coord_cd a j ha.1)).mul (coord_cd b j hb.1)) (hcs_prod i j) i
    have hpt : ∀ (i j : Fin d) (x : E d),
        fderiv ℝ (fun z => (a z).ofLp i * (a z).ofLp j * (b z).ofLp j) x (EuclideanSpace.single i 1) =
          fderiv ℝ (fun z => (a z).ofLp i) x (EuclideanSpace.single i 1) * (a x).ofLp j * (b x).ofLp j +
          (a x).ofLp i * fderiv ℝ (fun z => (a z).ofLp j) x (EuclideanSpace.single i 1) * (b x).ofLp j +
          (a x).ofLp i * (a x).ofLp j * fderiv ℝ (fun z => (b z).ofLp j) x (EuclideanSpace.single i 1) := by
      intro i j x
      have h1 := ((coord_cd a i ha.1).differentiable (by simp) x).hasFDerivAt
      have h2 := ((coord_cd a j ha.1).differentiable (by simp) x).hasFDerivAt
      have h3 := ((coord_cd b j hb.1).differentiable (by simp) x).hasFDerivAt
      have h123 : HasFDerivAt (fun z : E d => (a z).ofLp i * (a z).ofLp j * (b z).ofLp j) _ x :=
        (h1.mul h2).mul h3
      rw [h123.fderiv]
      simp [add_apply, smul_apply, smul_eq_mul]
      ring
    have hint_t : ∀ i j : Fin d,
        Integrable (fun x => fderiv ℝ (fun z => (a z).ofLp i * (a z).ofLp j * (b z).ofLp j) x
          (EuclideanSpace.single i 1)) := by
      intro i j
      have hcd := (((coord_cd a i ha.1).mul (coord_cd a j ha.1)).mul (coord_cd b j hb.1))
      have hcs := hcs_prod i j
      refine ((hcd.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => ?_
      by_contra hnot
      have hz := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd0 : fderiv ℝ (fun z => (a z).ofLp i * (a z).ofLp j * (b z).ofLp j) x = 0 := by
        rw [hz.fderiv_eq]; simp
      exact hx (by simp [hfd0])
    have hsum0 : ∫ x : E d, (∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fun z => (a z).ofLp i * (a z).ofLp j * (b z).ofLp j) x (EuclideanSpace.single i 1)) = 0 := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_t i j]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hint_t i j]
      exact Finset.sum_eq_zero fun j _ => hprod_int i j
    have hdiv0 : ∀ x : E d, ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fun z => (a z).ofLp i) x (EuclideanSpace.single i 1) * (a x).ofLp j * (b x).ofLp j = 0 := by
      intro x
      calc ∑ i : Fin d, ∑ j : Fin d,
            fderiv ℝ (fun z => (a z).ofLp i) x (EuclideanSpace.single i 1) * (a x).ofLp j * (b x).ofLp j
          = ∑ i : Fin d, (fderiv ℝ a x (EuclideanSpace.single i 1)).ofLp i *
              ∑ j : Fin d, (a x).ofLp j * (b x).ofLp j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [coord_fd a i x _ ha.1]; ring
        _ = (∑ i : Fin d, (fderiv ℝ a x (EuclideanSpace.single i 1)).ofLp i) *
              ∑ j : Fin d, (a x).ofLp j * (b x).ofLp j := by rw [Finset.sum_mul]
        _ = 0 := by rw [show ∑ i, (fderiv ℝ a x (EuclideanSpace.single i 1)).ofLp i = div' a x from rfl,
              ha.2.2.2 x, zero_mul]
    have hfn : (fun x : E d => ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fun z => (a z).ofLp i * (a z).ofLp j * (b z).ofLp j) x (EuclideanSpace.single i 1)) =
        fun x : E d => inner ℝ (fderiv ℝ a x (a x)) (b x) + inner ℝ (a x) (fderiv ℝ b x (a x)) := by
      ext x
      simp_rw [hpt, Finset.sum_add_distrib]
      rw [hdiv0 x, zero_add, expand_inner' a b x ha.1, expand_inner a b x hb.1]
    rw [hfn] at hsum0
    have hint1 : Integrable (fun x => inner ℝ (fderiv ℝ a x (a x)) (b x)) := by
      have hcont : Continuous (fun x => inner ℝ (fderiv ℝ a x (a x)) (b x)) :=
        ((ha.1.continuous_fderiv (by simp)).clm_apply ha.1.continuous).inner hb.1.continuous
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hb.2.1.isCompact fun x hx =>
          subset_tsupport b fun h0 => hx (by simp [h0]))
    have hint2 : Integrable (fun x => inner ℝ (a x) (fderiv ℝ b x (a x))) := by
      have hcont : Continuous (fun x => inner ℝ (a x) (fderiv ℝ b x (a x))) :=
        ha.1.continuous.inner ((hb.1.continuous_fderiv (by simp)).clm_apply ha.1.continuous)
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact ha.2.1.isCompact fun x hx =>
          subset_tsupport a fun h0 => hx (by simp [h0]))
    rw [integral_add hint1 hint2] at hsum0
    unfold F'
    linarith
  refine ⟨ibp u w hu hw, ?_⟩
  have hself := ibp u u hu hu
  have hsym : ∀ x : E d, inner ℝ (fderiv ℝ u x (u x)) (u x) = inner ℝ (u x) (fderiv ℝ u x (u x)) :=
    fun x => real_inner_comm _ _
  simp_rw [hsym] at hself
  unfold F' at hself ⊢
  linarith

private lemma holder_442 {d : ℕ} (a b : E d → E d) (g : E d → (E d →L[ℝ] E d))
    (ha : MemLp a 4 volume) (hb : MemLp b 4 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => inner ℝ (a x) (g x (b x))) volume ∧
    |∫ x, inner ℝ (a x) (g x (b x))| ≤
      (eLpNorm a 4 volume).toReal * (eLpNorm b 4 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have hmeas : AEStronglyMeasurable (fun x => inner ℝ (a x) (g x (b x))) volume :=
    ha.aestronglyMeasurable.inner (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.prodMk hb.aestronglyMeasurable))
  have hpt : ∀ x, ‖inner ℝ (a x) (g x (b x))‖ₑ ≤ ‖a x‖ₑ * ‖b x‖ₑ * ‖g x‖ₑ := by
    intro x
    have h1 : ‖inner ℝ (a x) (g x (b x))‖ ≤ ‖a x‖ * ‖g x (b x)‖ :=
      abs_real_inner_le_norm (a x) (g x (b x))
    have h2 : ‖g x (b x)‖ ≤ ‖g x‖ * ‖b x‖ := (g x).le_opNorm (b x)
    have h3 : ‖inner ℝ (a x) (g x (b x))‖ ≤ ‖a x‖ * ‖b x‖ * ‖g x‖ := by
      calc ‖inner ℝ (a x) (g x (b x))‖ ≤ ‖a x‖ * (‖g x‖ * ‖b x‖) :=
            le_trans h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = ‖a x‖ * ‖b x‖ * ‖g x‖ := by ring
    simpa only [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      ENNReal.ofReal_le_ofReal h3
  have ha_aem : AEMeasurable (fun x => ‖a x‖ₑ) volume := ha.aestronglyMeasurable.enorm
  have hb_aem : AEMeasurable (fun x => ‖b x‖ₑ) volume := hb.aestronglyMeasurable.enorm
  have hg_aem : AEMeasurable (fun x => ‖g x‖ₑ) volume := hg.aestronglyMeasurable.enorm
  have hcs1 : ∫⁻ x, ‖a x‖ₑ * ‖b x‖ₑ * ‖g x‖ₑ ∂volume ≤
      (∫⁻ x, (‖a x‖ₑ * ‖b x‖ₑ) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) *
      (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two (ha_aem.mul hb_aem) hg_aem
  have hcs2 : ∫⁻ x, (‖a x‖ₑ * ‖b x‖ₑ) ^ (2 : ℝ) ∂volume ≤
      (∫⁻ x, (‖a x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) *
      (∫⁻ x, (‖b x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
    have hmul : ∀ x, (‖a x‖ₑ * ‖b x‖ₑ) ^ (2 : ℝ) = ‖a x‖ₑ ^ (2 : ℝ) * ‖b x‖ₑ ^ (2 : ℝ) := fun x =>
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    simp_rw [hmul]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (ha_aem.pow_const _) (hb_aem.pow_const _)
  have hpow4 : ∀ x : E d, (‖x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) = ‖x‖ₑ ^ (4 : ℝ) := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have hbound_e : ∫⁻ x, ‖inner ℝ (a x) (g x (b x))‖ₑ ∂volume ≤
      eLpNorm a 4 volume * eLpNorm b 4 volume * eLpNorm g 2 volume := by
    calc ∫⁻ x, ‖inner ℝ (a x) (g x (b x))‖ₑ ∂volume
        ≤ ∫⁻ x, ‖a x‖ₑ * ‖b x‖ₑ * ‖g x‖ₑ ∂volume := lintegral_mono hpt
      _ ≤ (∫⁻ x, (‖a x‖ₑ * ‖b x‖ₑ) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) *
            (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := hcs1
      _ ≤ ((∫⁻ x, ‖a x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / 2 : ℝ) *
            (∫⁻ x, ‖b x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
            gcongr
            simpa only [hpow4] using hcs2
      _ = eLpNorm a 4 volume * eLpNorm b 4 volume * eLpNorm g 2 volume := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
                ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
                eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
                eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
            norm_num
  have hfin : eLpNorm a 4 volume * eLpNorm b 4 volume * eLpNorm g 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top) hg.eLpNorm_ne_top
  have hint : Integrable (fun x => inner ℝ (a x) (g x (b x))) volume :=
    ⟨hmeas, lt_of_le_of_lt hbound_e (lt_top_iff_ne_top.mpr hfin)⟩
  refine ⟨hint, ?_⟩
  have hle_norm : |∫ x, inner ℝ (a x) (g x (b x))| ≤
      (∫⁻ x, ‖inner ℝ (a x) (g x (b x))‖ₑ ∂volume).toReal := by
    have h := norm_integral_le_lintegral_norm (μ := volume) (fun x => inner ℝ (a x) (g x (b x)))
    have heq : (∫⁻ x, ‖inner ℝ (a x) (g x (b x))‖ₑ ∂volume) =
        ∫⁻ x, ENNReal.ofReal |inner ℝ (a x) (g x (b x))| ∂volume := by
      congr 1; ext x; rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
    rw [heq]
    simpa [Real.norm_eq_abs] using h
  refine le_trans hle_norm ?_
  calc (∫⁻ x, ‖inner ℝ (a x) (g x (b x))‖ₑ ∂volume).toReal
      ≤ (eLpNorm a 4 volume * eLpNorm b 4 volume * eLpNorm g 2 volume).toReal :=
        ENNReal.toReal_mono hfin hbound_e
    _ = (eLpNorm a 4 volume).toReal * (eLpNorm b 4 volume).toReal * (eLpNorm g 2 volume).toReal := by
        simp [ENNReal.toReal_mul]

private lemma part2 {d : ℕ} (u v w : E d → E d)
    (hu : MemLp u 4 volume) (hv : MemLp v 4 volume) (hw : MemLp (fderiv ℝ w) 2 volume) :
    Integrable (fun x => inner ℝ (u x) (fderiv ℝ w x (u x))) volume ∧
    |F' u w - F' v w| ≤ (norm4' u + norm4' v) * norm4' (u - v) * gradNorm' w := by
  have ⟨hiu, _⟩ := holder_442 u u (fderiv ℝ w) hu hu hw
  have ⟨hiv, _⟩ := holder_442 v v (fderiv ℝ w) hv hv hw
  have ⟨hi1, hb1⟩ := holder_442 (u - v) u (fderiv ℝ w) (hu.sub hv) hu hw
  have ⟨hi2, hb2⟩ := holder_442 v (u - v) (fderiv ℝ w) hv (hu.sub hv) hw
  refine ⟨hiu, ?_⟩
  have hdiff : F' u w - F' v w =
      -((∫ x, inner ℝ ((u - v) x) (fderiv ℝ w x (u x))) +
        (∫ x, inner ℝ (v x) (fderiv ℝ w x ((u - v) x)))) := by
    unfold F'
    rw [← integral_add hi1 hi2]
    have heq : (fun x => inner ℝ ((u - v) x) (fderiv ℝ w x (u x)) +
          inner ℝ (v x) (fderiv ℝ w x ((u - v) x))) =
        fun x => inner ℝ (u x) (fderiv ℝ w x (u x)) - inner ℝ (v x) (fderiv ℝ w x (v x)) := by
      ext x
      simp only [Pi.sub_apply, inner_sub_left, map_sub, inner_sub_right]
      ring
    rw [heq, integral_sub hiu hiv]
    ring
  rw [hdiff, abs_neg]
  calc |(∫ x, inner ℝ ((u - v) x) (fderiv ℝ w x (u x))) +
          (∫ x, inner ℝ (v x) (fderiv ℝ w x ((u - v) x)))|
      ≤ |∫ x, inner ℝ ((u - v) x) (fderiv ℝ w x (u x))| +
          |∫ x, inner ℝ (v x) (fderiv ℝ w x ((u - v) x))| := abs_add_le _ _
    _ ≤ norm4' (u - v) * norm4' u * gradNorm' w + norm4' v * norm4' (u - v) * gradNorm' w :=
        add_le_add hb1 hb2
    _ = (norm4' u + norm4' v) * norm4' (u - v) * gradNorm' w := by ring

private lemma part3 {d : ℕ} {Λ : Set (E d)} (N M : (E d → E d) → ℝ)
    (hN : ∀ (c : ℝ) u, N (c • u) = |c| * N u)
    (hlip : ∀ u v w, IsTest' Λ u → IsTest' Λ v → IsTest' Λ w →
      |F' u w - F' v w| ≤ N (u - v) * M w)
    (u w : E d → E d) (hu : IsTest' Λ u) (hw : IsTest' Λ w) : F' u w = 0 := by
  have h0 : IsTest' Λ (0 : E d → E d) := by
    refine ⟨contDiff_const, HasCompactSupport.zero, by simp, fun x => ?_⟩
    simp [div']
  have hscale : ∀ c : ℝ, IsTest' Λ (c • u) := fun c => by
    refine ⟨hu.1.const_smul c, hu.2.1.smul_left, ?_, fun x => ?_⟩
    · refine Set.Subset.trans (tsupport_smul_subset_right (fun _ => c) u) hu.2.2.1
    · unfold div'
      have hfd : fderiv ℝ (c • u) x = c • fderiv ℝ u x :=
        ((hu.1.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv
      simp only [hfd, smul_apply, PiLp.smul_apply, smul_eq_mul,
        ← Finset.mul_sum]
      rw [show ∑ i, (fderiv ℝ u x (EuclideanSpace.single i 1)) i = div' u x from rfl,
        hu.2.2.2 x, mul_zero]
  have hF0 : F' 0 w = 0 := by simp [F']
  have hFc : ∀ c : ℝ, F' (c • u) w = c ^ 2 * F' u w := fun c => by
    unfold F'
    simp only [Pi.smul_apply, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have : (fun x => c * (c * inner ℝ (u x) (fderiv ℝ w x (u x)))) =
        fun x => c ^ 2 * inner ℝ (u x) (fderiv ℝ w x (u x)) := by ext x; ring
    rw [this, integral_const_mul]
    ring
  by_contra hne
  have hpos : 0 < |F' u w| := abs_pos.mpr hne
  let c : ℝ := max 1 (|N u * M w| / |F' u w| + 1)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h := hlip (c • u) 0 w (hscale c) h0 hw
  rw [hFc c, hF0, sub_zero, sub_zero, hN c u, abs_mul, abs_of_nonneg (sq_nonneg c),
    abs_of_pos hc_pos] at h
  have h1 : c * |F' u w| ≤ N u * M w := by
    have : c * (c * |F' u w|) ≤ c * (N u * M w) := by linarith
    exact le_of_mul_le_mul_left this hc_pos
  have h2 : |N u * M w| < c * |F' u w| := by
    have hc_ge : |N u * M w| / |F' u w| + 1 ≤ c := le_max_right _ _
    have := mul_le_mul_of_nonneg_right hc_ge hpos.le
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
    linarith
  linarith [le_abs_self (N u * M w)]

private lemma norm4_smul {d : ℕ} (c : ℝ) (u : E d → E d) :
    norm4' (c • u) = |c| * norm4' u := by
  unfold norm4'
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]

private lemma norm4_add_le {d : ℕ} (u v : E d → E d)
    (hu : MemLp u 4 volume) (hv : MemLp v 4 volume) :
    norm4' (u + v) ≤ norm4' u + norm4' v := by
  unfold norm4'
  have h := eLpNorm_add_le hu.aestronglyMeasurable hv.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 4)
  calc (eLpNorm (u + v) 4 volume).toReal
      ≤ (eLpNorm u 4 volume + eLpNorm v 4 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩) h
    _ = (eLpNorm u 4 volume).toReal + (eLpNorm v 4 volume).toReal :=
        ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top

private lemma norm4_sub_comm {d : ℕ} (u v : E d → E d) :
    norm4' (u - v) = norm4' (v - u) := by
  have : u - v = (-1 : ℝ) • (v - u) := by ext x; simp
  rw [this, norm4_smul]; simp

private lemma cut_lip {d : ℕ} {R : ℝ} (hR : 0 < R) (u v : E d → E d)
    (hu : MemLp u 4 volume) (hv : MemLp v 4 volume) :
    norm4' (cut' R u - cut' R v) ≤ 2 * norm4' (u - v) := by
  have haux : ∀ a b : E d → E d, MemLp a 4 volume → MemLp b 4 volume →
      norm4' a ≤ norm4' b → norm4' (cut' R a - cut' R b) ≤ 2 * norm4' (a - b) := by
    intro a b ha hb hle
    have htri : norm4' b - norm4' a ≤ norm4' (a - b) := by
      have h := norm4_add_le a (b - a) ha (hb.sub ha)
      rw [show a + (b - a) = b by ext x; simp, norm4_sub_comm b a] at h
      linarith
    by_cases hbR : norm4' b ≤ R
    · have haR : norm4' a ≤ R := le_trans hle hbR
      simp only [cut', if_pos haR, if_pos hbR, one_smul]
      linarith [ENNReal.toReal_nonneg (a := eLpNorm (a - b) 4 volume)]
    · push Not at hbR
      have hb_pos : 0 < norm4' b := lt_trans hR hbR
      by_cases haR : norm4' a ≤ R
      · simp only [cut', if_pos haR, if_neg (not_le_of_gt hbR), one_smul]
        have heq : a - (R / norm4' b) • b = (a - b) + (1 - R / norm4' b) • b := by
          ext x; simp [sub_smul]
        rw [heq]
        calc norm4' ((a - b) + (1 - R / norm4' b) • b)
            ≤ norm4' (a - b) + norm4' ((1 - R / norm4' b) • b) :=
              norm4_add_le _ _ (ha.sub hb) (hb.const_smul _)
          _ = norm4' (a - b) + |1 - R / norm4' b| * norm4' b := by rw [norm4_smul]
          _ = norm4' (a - b) + (norm4' b - R) := by
              have hnn : 0 ≤ 1 - R / norm4' b := by
                rw [sub_nonneg, div_le_one hb_pos]; exact hbR.le
              rw [abs_of_nonneg hnn]
              congr 1
              field_simp [hb_pos.ne']
          _ ≤ 2 * norm4' (a - b) := by linarith
      · push Not at haR
        have ha_pos : 0 < norm4' a := lt_trans hR haR
        simp only [cut', if_neg (not_le_of_gt haR), if_neg (not_le_of_gt hbR)]
        have heq : (R / norm4' a) • a - (R / norm4' b) • b =
            (R / norm4' a) • (a - b) + (R / norm4' a - R / norm4' b) • b := by
          ext x; simp [smul_sub, sub_smul]
        rw [heq]
        calc norm4' ((R / norm4' a) • (a - b) + (R / norm4' a - R / norm4' b) • b)
            ≤ norm4' ((R / norm4' a) • (a - b)) + norm4' ((R / norm4' a - R / norm4' b) • b) :=
              norm4_add_le _ _ ((ha.sub hb).const_smul _) (hb.const_smul _)
          _ = |R / norm4' a| * norm4' (a - b) + |R / norm4' a - R / norm4' b| * norm4' b := by
              rw [norm4_smul, norm4_smul]
          _ = (R / norm4' a) * norm4' (a - b) + (R / norm4' a) * (norm4' b - norm4' a) := by
              have h1 : 0 ≤ R / norm4' a := div_nonneg hR.le ha_pos.le
              have h2 : 0 ≤ R / norm4' a - R / norm4' b :=
                sub_nonneg.mpr (div_le_div_of_nonneg_left hR.le ha_pos hle)
              rw [abs_of_nonneg h1, abs_of_nonneg h2]
              congr 1
              field_simp [ha_pos.ne', hb_pos.ne']
          _ ≤ 1 * norm4' (a - b) + 1 * (norm4' b - norm4' a) := by
              have hle1 : R / norm4' a ≤ 1 := (div_le_one ha_pos).mpr haR.le
              have hnn1 : 0 ≤ norm4' (a - b) := ENNReal.toReal_nonneg
              have hnn2 : 0 ≤ norm4' b - norm4' a := sub_nonneg.mpr hle
              exact add_le_add (mul_le_mul_of_nonneg_right hle1 hnn1)
                (mul_le_mul_of_nonneg_right hle1 hnn2)
          _ ≤ 2 * norm4' (a - b) := by linarith
  rcases le_total (norm4' u) (norm4' v) with h | h
  · exact haux u v hu hv h
  · rw [norm4_sub_comm (cut' R u) (cut' R v), norm4_sub_comm u v]
    exact haux v u hv hu h

private lemma part4 {d : ℕ} (R : ℝ) (hR : 0 < R) (u v w : E d → E d)
    (hu : MemLp u 4 volume) (hv : MemLp v 4 volume) (hw : MemLp (fderiv ℝ w) 2 volume) :
    (norm4' u ≤ R → F' (cut' R u) w = F' u w) ∧
    |F' (cut' R u) w - F' (cut' R v) w| ≤ 4 * R * norm4' (u - v) * gradNorm' w := by
  refine ⟨fun h => by simp [cut', if_pos h], ?_⟩
  have hnorm_le : ∀ a : E d → E d, norm4' (cut' R a) ≤ R := fun a => by
    unfold cut'
    split_ifs with h
    · simpa using h
    · rw [norm4_smul, abs_of_nonneg (div_nonneg hR.le (show 0 ≤ norm4' a from ENNReal.toReal_nonneg))]
      have hpos : 0 < norm4' a := lt_trans hR (lt_of_not_ge h)
      rw [div_mul_cancel₀ _ hpos.ne']
  have hcu : MemLp (cut' R u) 4 volume := hu.const_smul _
  have hcv : MemLp (cut' R v) 4 volume := hv.const_smul _
  have hp2 := (part2 (cut' R u) (cut' R v) w hcu hcv hw).2
  have hclip := cut_lip hR u v hu hv
  have hgn_nn : 0 ≤ gradNorm' w := ENNReal.toReal_nonneg
  calc |F' (cut' R u) w - F' (cut' R v) w|
      ≤ (norm4' (cut' R u) + norm4' (cut' R v)) * norm4' (cut' R u - cut' R v) * gradNorm' w := hp2
    _ ≤ (R + R) * (2 * norm4' (u - v)) * gradNorm' w := by
        have hsum : norm4' (cut' R u) + norm4' (cut' R v) ≤ R + R :=
          add_le_add (hnorm_le u) (hnorm_le v)
        have hnn1 : 0 ≤ norm4' (cut' R u - cut' R v) := ENNReal.toReal_nonneg
        have hnn2 : 0 ≤ R + R := by linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hsum hclip hnn1 hnn2) hgn_nn
    _ = 4 * R * norm4' (u - v) * gradNorm' w := by ring

end MO256759

theorem OMA.solution : type_of% @OMA.S_mo_256759.main := fun _ _ =>
  ⟨MO256759.part1, MO256759.part2, MO256759.part3, MO256759.part4⟩
