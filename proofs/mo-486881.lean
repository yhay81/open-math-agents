import OMAStatements.S_mo_486881
import Mathlib

namespace OMA.P_mo_486881

open OMA.S_mo_486881 Filter Topology

private lemma norm_pow_r_smul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} (hr0 : 0 < r) (k : ℕ) (x : E) :
    ‖(r : ℂ) ^ k • x‖ = r ^ k * ‖x‖ := by
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0)]

private lemma summable_tail_norm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a : ℕ → E} (ha : IsNull a) (n : ℕ) :
    Summable (fun k => ‖(r : ℂ) ^ k • a (n + k)‖) := by
  have hbound : ∃ C : ℝ, ∀ k : ℕ, ‖a (n + k)‖ ≤ C := by
    have hnorm : Tendsto (fun m => ‖a m‖) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp ha
    have hev : ∀ᶠ m in atTop, ‖a m‖ < 1 := hnorm.eventually (gt_mem_nhds zero_lt_one)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let C : ℝ := 1 + ∑ i ∈ Finset.range N, ‖a i‖
    refine ⟨C, fun k => ?_⟩
    by_cases hk : N ≤ n + k
    · have h1 : ‖a (n + k)‖ ≤ 1 := le_of_lt (hN (n + k) hk)
      have h2 : 0 ≤ ∑ i ∈ Finset.range N, ‖a i‖ :=
        Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      linarith
    · have hmem : n + k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have h1 : ‖a (n + k)‖ ≤ ∑ i ∈ Finset.range N, ‖a i‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) hmem
      linarith
  obtain ⟨C, hC⟩ := hbound
  have hgeom : Summable (fun k : ℕ => r ^ k * C) :=
    (summable_geometric_of_lt_one (le_of_lt hr0) hr1).mul_right C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
  rw [norm_pow_r_smul hr0]
  exact mul_le_mul_of_nonneg_left (hC k) (pow_nonneg (le_of_lt hr0) k)

private lemma part_gaseous (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ a : ℕ → E, IsNull a → Summable (fun i => ‖(r : ℂ) ^ i • a i‖) ∧
        Summable (fun i => (r : ℂ) ^ i • a i)) ∧
    (∀ a : ℕ → E, IsNull a → IsNull (shiftOp r a)) ∧
    (∀ a₁ a₂ : ℕ → E, IsNull a₁ → IsNull a₂ → shiftOp r a₁ = shiftOp r a₂ → a₁ = a₂) ∧
    (∀ b : ℕ → E, IsNull b →
      IsNull (fun n => ∑' k : ℕ, (r : ℂ) ^ k • b (n + k)) ∧
      shiftOp r (fun n => ∑' k : ℕ, (r : ℂ) ^ k • b (n + k)) = b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    have hsn : Summable (fun i => ‖(r : ℂ) ^ i • a i‖) := by
      simpa using summable_tail_norm hr0 hr1 ha 0
    exact ⟨hsn, hsn.of_norm⟩
  · intro a ha
    have h1 : Tendsto (fun n => a (n + 1)) atTop (nhds 0) :=
      ha.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => (r : ℂ) • a (n + 1)) atTop (nhds ((r : ℂ) • (0 : E))) :=
      h1.const_smul (r : ℂ)
    rw [smul_zero] at h2
    have h3 : Tendsto (fun n => a n - (r : ℂ) • a (n + 1)) atTop (nhds (0 - 0)) := ha.sub h2
    rw [sub_zero] at h3
    exact h3
  · intro a₁ a₂ ha₁ ha₂ heq
    funext n
    have hstep : ∀ k : ℕ, a₁ n - a₂ n = (r : ℂ) ^ k • (a₁ (n + k) - a₂ (n + k)) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have hm : a₁ (n + m) - (r : ℂ) • a₁ (n + m + 1) =
            a₂ (n + m) - (r : ℂ) • a₂ (n + m + 1) := congrFun heq (n + m)
        have hdiff : a₁ (n + m) - a₂ (n + m) =
            (r : ℂ) • (a₁ (n + m + 1) - a₂ (n + m + 1)) := by
          rw [smul_sub]
          have := sub_eq_sub_iff_sub_eq_sub.mp hm
          exact this
        rw [ih, hdiff, smul_smul, ← pow_succ]
        congr 2
    have hlim : Tendsto (fun k : ℕ => ‖(r : ℂ) ^ k • (a₁ (n + k) - a₂ (n + k))‖)
        atTop (nhds 0) := by
      have hrlim : Tendsto (fun k : ℕ => r ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr0) hr1
      have hdiff_lim : Tendsto (fun k : ℕ => ‖a₁ (n + k) - a₂ (n + k)‖) atTop (nhds 0) := by
        have hsub : Tendsto (fun k : ℕ => a₁ (n + k) - a₂ (n + k)) atTop (nhds (0 - 0)) := by
          simpa [Function.comp, add_comm] using
            (ha₁.comp (tendsto_add_atTop_nat n)).sub (ha₂.comp (tendsto_add_atTop_nat n))
        rw [sub_self] at hsub
        exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
      have hmul := hrlim.mul hdiff_lim
      rw [zero_mul] at hmul
      refine hmul.congr (fun k => ?_)
      exact (norm_pow_r_smul hr0 k _).symm
    have hconst : Tendsto (fun _ : ℕ => ‖a₁ n - a₂ n‖) atTop (nhds 0) :=
      hlim.congr (fun k => by rw [← hstep k])
    have hz : ‖a₁ n - a₂ n‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  · intro b hb
    constructor
    · dsimp [IsNull]
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h1mr : 0 < 1 - r := by linarith
      have hnorm : Tendsto (fun m => ‖b m‖) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hb
      have hev : ∀ᶠ m in atTop, ‖b m‖ < ε * (1 - r) / 2 :=
        hnorm.eventually (gt_mem_nhds (by linarith [mul_pos hε h1mr]))
      rw [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_zero_right]
      have hsn := summable_tail_norm hr0 hr1 hb n
      have hle1 : ‖∑' k : ℕ, (r : ℂ) ^ k • b (n + k)‖ ≤ ∑' k : ℕ, ‖(r : ℂ) ^ k • b (n + k)‖ :=
        norm_tsum_le_tsum_norm hsn
      have hle2 : ∑' k : ℕ, ‖(r : ℂ) ^ k • b (n + k)‖ ≤
          ∑' k : ℕ, r ^ k * (ε * (1 - r) / 2) := by
        refine hsn.tsum_le_tsum (fun k => ?_)
          ((summable_geometric_of_lt_one (le_of_lt hr0) hr1).mul_right _)
        rw [norm_pow_r_smul hr0]
        exact mul_le_mul_of_nonneg_left (le_of_lt (hN (n + k) (by omega)))
          (pow_nonneg (le_of_lt hr0) k)
      rw [tsum_mul_right, tsum_geometric_of_lt_one (le_of_lt hr0) hr1] at hle2
      have hval : (1 - r)⁻¹ * (ε * (1 - r) / 2) = ε / 2 := by field_simp
      rw [hval] at hle2
      linarith [hle1, hle2]
    · funext n
      dsimp [shiftOp]
      have hs : Summable (fun k : ℕ => (r : ℂ) ^ k • b (n + k)) :=
        (summable_tail_norm hr0 hr1 hb n).of_norm
      rw [hs.tsum_eq_zero_add]
      have hshift : ∑' k : ℕ, (r : ℂ) ^ (k + 1) • b (n + (k + 1)) =
          (r : ℂ) • ∑' k : ℕ, (r : ℂ) ^ k • b (n + 1 + k) := by
        rw [← tsum_const_smul'' (r : ℂ)]
        congr 1; funext k
        rw [pow_succ', mul_smul, show n + (k + 1) = n + 1 + k by omega]
      rw [hshift, pow_zero, one_smul, add_zero]
      simp only [Complex.coe_smul, add_sub_cancel_right]

end OMA.P_mo_486881

theorem OMA.solution : type_of% @OMA.S_mo_486881.main := by
  refine ⟨OMA.P_mo_486881.part_gaseous, ?_⟩
  refine ⟨fun i => ((i + 1 : ℕ) : ℂ)⁻¹, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun i : ℕ => (1 : ℝ) / (i + 1 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [OMA.S_mo_486881.IsNull, tendsto_zero_iff_norm_tendsto_zero]
    refine h1.congr (fun i => ?_)
    simp only [one_div, norm_inv]
    congr 1
    rw [show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by push_cast; rfl, Complex.norm_natCast]
  · intro hs
    have hr : Summable (fun i : ℕ => ((i + 1 : ℕ) : ℝ)⁻¹) := by
      have hc : Summable (fun i : ℕ => Complex.re ((1 : ℂ) ^ i • ((i + 1 : ℕ) : ℂ)⁻¹)) :=
        Complex.reCLM.summable hs
      refine hc.congr (fun i => ?_)
      rw [one_pow, one_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hharm : Summable (fun i : ℕ => (i : ℝ)⁻¹) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hr
    exact Real.not_summable_natCast_inv hharm
