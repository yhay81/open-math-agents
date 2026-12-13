import OMAStatements.S_mo_499570
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_499570

private lemma rot_mem {n : ℕ} (θ : ℝ) (p : Stiefel2 n) :
    let u := Real.cos θ • p.1.1 + Real.sin θ • p.1.2
    let v := (-Real.sin θ) • p.1.1 + Real.cos θ • p.1.2
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 := by
  intro u v
  have h1 : inner ℝ p.1.1 p.1.1 = 1 := by
    rw [real_inner_self_eq_norm_sq, p.2.1, one_pow]
  have h2 : inner ℝ p.1.2 p.1.2 = 1 := by
    rw [real_inner_self_eq_norm_sq, p.2.2.1, one_pow]
  have h12 : inner ℝ p.1.1 p.1.2 = 0 := p.2.2.2
  have h21 : inner ℝ p.1.2 p.1.1 = 0 := by rw [real_inner_comm, h12]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h1, h2, h12, h21]
    nlinarith
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h1, h2, h12, h21]
    nlinarith
  have hu : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have huv : inner ℝ u v = 0 := by
    simp only [u, v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h1, h2, h12, h21]
    ring
  exact ⟨hu, hv, huv⟩

theorem OMA.solution : type_of% @OMA.S_mo_499570.main := by
  intro n
  let H : ContinuousMap.Homotopy (ContinuousMap.id (Stiefel2 n)) (antipodalMap n) := {
    toFun := fun x =>
      ⟨(Real.cos (Real.pi * x.1) • x.2.1.1 + Real.sin (Real.pi * x.1) • x.2.1.2,
        (-Real.sin (Real.pi * x.1)) • x.2.1.1 + Real.cos (Real.pi * x.1) • x.2.1.2),
       rot_mem (Real.pi * x.1) x.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hθ : Continuous (fun x : unitInterval × Stiefel2 n => Real.pi * (x.1 : ℝ)) :=
        continuous_const.mul (continuous_subtype_val.comp continuous_fst)
      have hv1 : Continuous (fun x : unitInterval × Stiefel2 n => x.2.1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
      have hv2 : Continuous (fun x : unitInterval × Stiefel2 n => x.2.1.2) :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
      exact (((Real.continuous_cos.comp hθ).smul hv1).add
        ((Real.continuous_sin.comp hθ).smul hv2)).prodMk
        (((Real.continuous_sin.comp hθ).neg.smul hv1).add
        ((Real.continuous_cos.comp hθ).smul hv2))
    map_zero_left := fun p => by
      apply Subtype.ext
      simp [Real.cos_zero, Real.sin_zero]
    map_one_left := fun p => by
      apply Subtype.ext
      simp [antipodalMap, Real.cos_pi, Real.sin_pi]
  }
  exact ⟨H⟩
