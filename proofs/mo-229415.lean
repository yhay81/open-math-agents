import OMAStatements.S_mo_229415
import Mathlib

open OMA.S_mo_229415

namespace OMA_Helpers

private lemma measurable_fourierPartialSum_norm (c : ℤ → ℂ) (N : ℕ) :
    Measurable (fun x : ℝ => ‖fourierPartialSum c N x‖) := by
  have hcont : Continuous (fun x : ℝ => fourierPartialSum c N x) := by
    unfold fourierPartialSum
    refine continuous_finsetSum _ fun k _ => ?_
    exact continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  exact continuous_norm.measurable.comp hcont.measurable

private lemma measurable_apply_nat {g : ℕ → ℝ → ℝ} (hg : ∀ k, Measurable (g k))
    {n : ℝ → ℕ} (hn : Measurable n) :
    Measurable (fun x : ℝ => g (n x) x) := by
  intro s hs
  have hpre : (fun x : ℝ => g (n x) x) ⁻¹' s = ⋃ k : ℕ, (n ⁻¹' {k} ∩ g k ⁻¹' s) := by
    ext x
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun k =>
    (hn (measurableSet_singleton k)).inter (hg k hs)

private lemma exists_measurable_argmax (c : ℤ → ℂ) :
    ∀ M : ℕ, 1 ≤ M →
      ∃ n : ℝ → ℕ, Measurable n ∧
        ∀ x : ℝ, 1 ≤ n x ∧ n x ≤ M ∧
          ∀ N : ℕ, 1 ≤ N → N ≤ M →
            ‖fourierPartialSum c N x‖ ≤ ‖fourierPartialSum c (n x) x‖ := by
  intro M hM
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨fun _ => 1, measurable_const, fun x => ⟨le_rfl, le_rfl, fun N h1 h2 => ?_⟩⟩
      have hN : N = 1 := by omega
      subst hN
      exact le_rfl
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨n, hn_meas, hn_spec⟩ := ih hm1
      let A : Set ℝ := {x : ℝ | ‖fourierPartialSum c (m + 1) x‖ ≤ ‖fourierPartialSum c (n x) x‖}
      have hA : MeasurableSet A := by
        have h1 : Measurable (fun x : ℝ => ‖fourierPartialSum c (m + 1) x‖) :=
          measurable_fourierPartialSum_norm c (m + 1)
        have h2 : Measurable (fun x : ℝ => ‖fourierPartialSum c (n x) x‖) :=
          measurable_apply_nat (measurable_fourierPartialSum_norm c) hn_meas
        exact measurableSet_le h1 h2
      let n' : ℝ → ℕ := fun x => if x ∈ A then n x else m + 1
      have hn'_meas : Measurable n' := Measurable.ite hA hn_meas measurable_const
      refine ⟨n', hn'_meas, fun x => ?_⟩
      obtain ⟨hn1, hnm, hmax⟩ := hn_spec x
      by_cases hx : x ∈ A
      · refine ⟨by simp [n', hx, hn1], by simp [n', hx]; omega, fun N hN1 hNm => ?_⟩
        simp only [n', hx, ↓reduceIte]
        by_cases hNle : N ≤ m
        · exact hmax N hN1 hNle
        · have hNeq : N = m + 1 := by omega
          subst hNeq
          exact hx
      · refine ⟨by simp [n', hx], by simp [n', hx], fun N hN1 hNm => ?_⟩
        simp only [n', hx, ↓reduceIte]
        by_cases hNle : N ≤ m
        · have hlt : ‖fourierPartialSum c (n x) x‖ < ‖fourierPartialSum c (m + 1) x‖ :=
            not_le.mp hx
          exact (hmax N hN1 hNle).trans hlt.le
        · have hNeq : N = m + 1 := by omega
          subst hNeq
          exact le_rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_229415.main := by
  intro c M hM
  exact OMA_Helpers.exists_measurable_argmax c M hM
