import OMAStatements.S_mo_383039
import Mathlib

namespace OMA.P_mo_383039

open OMA.S_mo_383039 MvPolynomial

lemma continuous_mvEval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous (fun w : Fin n → ℂ => MvPolynomial.eval w P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa using (continuous_const : Continuous (fun _ : Fin n → ℂ => c))
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (continuous_apply i)

lemma cauchy_root_bound {d : ℕ} (hd : 0 < d) {c : Fin d → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ k : Fin d, ‖c k‖ ≤ C) {z : ℂ}
    (hroot : z ^ d + ∑ k : Fin d, c k * z ^ k.val = 0) :
    ‖z‖ ≤ 1 + (d : ℝ) * C := by
  by_cases hz : ‖z‖ ≤ 1
  · have hmul : 0 ≤ (d : ℝ) * C := mul_nonneg (Nat.cast_nonneg d) hC
    linarith
  · push Not at hz
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_eq : z ^ d = - ∑ k : Fin d, c k * z ^ k.val := eq_neg_of_add_eq_zero_left hroot
    have hnorm_zd : ‖z‖ ^ d ≤ ∑ k : Fin d, C * ‖z‖ ^ k.val := by
      calc ‖z‖ ^ d = ‖z ^ d‖ := (norm_pow z d).symm
        _ = ‖∑ k : Fin d, c k * z ^ k.val‖ := by rw [hz_eq, norm_neg]
        _ ≤ ∑ k : Fin d, ‖c k * z ^ k.val‖ := norm_sum_le _ _
        _ = ∑ k : Fin d, ‖c k‖ * ‖z‖ ^ k.val := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_pow]
        _ ≤ ∑ k : Fin d, C * ‖z‖ ^ k.val := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_right (hc k) (pow_nonneg (le_of_lt hz_pos) _)
    have hpow_le : ∀ k : Fin d, ‖z‖ ^ k.val ≤ ‖z‖ ^ (d - 1) := fun k =>
      pow_le_pow_right₀ (le_of_lt hz) (Nat.le_sub_one_of_lt k.isLt)
    have hsum_le : ∑ k : Fin d, C * ‖z‖ ^ k.val ≤ (d : ℝ) * C * ‖z‖ ^ (d - 1) := by
      calc ∑ k : Fin d, C * ‖z‖ ^ k.val
          ≤ ∑ _k : Fin d, C * ‖z‖ ^ (d - 1) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpow_le k) hC
        _ = (d : ℝ) * (C * ‖z‖ ^ (d - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (d : ℝ) * C * ‖z‖ ^ (d - 1) := by ring
    have hzd : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    have hle : ‖z‖ * ‖z‖ ^ (d - 1) ≤ (d : ℝ) * C * ‖z‖ ^ (d - 1) := by
      linarith
    have hpow_pos : 0 < ‖z‖ ^ (d - 1) := pow_pos hz_pos _
    have hz_le : ‖z‖ ≤ (d : ℝ) * C := le_of_mul_le_mul_right hle hpow_pos
    linarith

lemma integral_implies_bounded {n : ℕ} (V : Set (Fin n → ℂ)) (v : Fin n → ℂ)
    (g h : MvPolynomial (Fin n) ℂ) (hint : IsIntegralAt V v g h) :
    IsLocallyBoundedAt V v g h := by
  rcases hint with ⟨d, p, q, hd, hqv, heq⟩
  have hcont_q : Continuous (fun w : Fin n → ℂ => MvPolynomial.eval w q) := continuous_mvEval q
  have hopen_q : IsOpen {w : Fin n → ℂ | MvPolynomial.eval w q ≠ 0} :=
    isOpen_ne.preimage hcont_q
  obtain ⟨rq, hrq, hball_q⟩ := Metric.isOpen_iff.mp hopen_q v hqv
  let C : ℝ := 1 + ∑ k : Fin d, ‖MvPolynomial.eval v (p k) / MvPolynomial.eval v q‖
  have hC_nonneg : 0 ≤ C := by
    have : 0 ≤ ∑ k : Fin d, ‖MvPolynomial.eval v (p k) / MvPolynomial.eval v q‖ :=
      Finset.sum_nonneg fun k _ => norm_nonneg _
    linarith
  have hopen_k : ∀ k : Fin d,
      ∃ rk > (0 : ℝ), ∀ w : Fin n → ℂ, dist w v < rk →
        ‖MvPolynomial.eval w (p k) / MvPolynomial.eval w q‖ ≤ C := by
    intro k
    have hcont_pk : ContinuousAt (fun w : Fin n → ℂ => MvPolynomial.eval w (p k) / MvPolynomial.eval w q) v :=
      (continuous_mvEval (p k)).continuousAt.div hcont_q.continuousAt hqv
    have hnorm_lt : ‖MvPolynomial.eval v (p k) / MvPolynomial.eval v q‖ < C := by
      have hsingle : ‖MvPolynomial.eval v (p k) / MvPolynomial.eval v q‖ ≤
          ∑ j : Fin d, ‖MvPolynomial.eval v (p j) / MvPolynomial.eval v q‖ :=
        Finset.single_le_sum (f := fun j => ‖MvPolynomial.eval v (p j) / MvPolynomial.eval v q‖)
          (fun j _ => norm_nonneg _) (Finset.mem_univ k)
      linarith
    have hlt : ∀ᶠ w in nhds v, ‖MvPolynomial.eval w (p k) / MvPolynomial.eval w q‖ < C :=
      (continuous_norm.continuousAt.comp hcont_pk).eventually (gt_mem_nhds hnorm_lt)
    obtain ⟨rk, hrk, hsub⟩ := Metric.eventually_nhds_iff.mp hlt
    exact ⟨rk, hrk, fun w hw => le_of_lt (hsub hw)⟩
  choose rk hrk hbound using hopen_k
  have huniv : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let r : ℝ := min rq (Finset.univ.inf' huniv rk)
  have hr_pos : 0 < r := by
    refine lt_min hrq ?_
    rw [Finset.lt_inf'_iff huniv]
    intro k _
    exact hrk k
  refine ⟨r, hr_pos, 1 + (d : ℝ) * C, fun w hwV hwdist hwh => ?_⟩
  have hwq : MvPolynomial.eval w q ≠ 0 :=
    hball_q (lt_of_lt_of_le hwdist (min_le_left _ _))
  have hc : ∀ k : Fin d, ‖MvPolynomial.eval w (p k) / MvPolynomial.eval w q‖ ≤ C := fun k => by
    apply hbound k w
    have hle1 : r ≤ Finset.univ.inf' huniv rk := min_le_right _ _
    have hle2 : Finset.univ.inf' huniv rk ≤ rk k :=
      Finset.inf'_le _ (Finset.mem_univ k)
    linarith
  exact cauchy_root_bound hd hC_nonneg hc (heq w hwV hwh hwq)

end OMA.P_mo_383039

open OMA.S_mo_383039 OMA.P_mo_383039

theorem OMA.solution : type_of% @OMA.S_mo_383039.main := by
  refine ⟨fun n V v g h hint => integral_implies_bounded V v g h hint, ?_⟩
  intro n V v hnorm g h hint
  exact hnorm g h (integral_implies_bounded V v g h hint)
