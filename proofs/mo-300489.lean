import OMAStatements.S_mo_300489
import Mathlib

open OMA.S_mo_300489 Filter
open scoped Topology

private lemma ultra_add_le_max {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (a b : K) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [dist_eq_norm, sub_eq_add_neg] using dist_triangle_max a 0 (-b)

private lemma ultra_sub_le_max {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using ultra_add_le_max a (-b)

private lemma ultra_add_eq_max_of_lt {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {a b : K} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  refine le_antisymm ?_ ?_
  · exact (ultra_add_le_max a b).trans (max_eq_left h.le).le
  · have h1 : ‖a‖ ≤ max ‖a + b‖ ‖b‖ := by
      simpa [add_sub_cancel_right] using ultra_sub_le_max (a + b) b
    rcases le_max_iff.mp h1 with hle | hle
    · exact hle
    · exact (not_lt_of_ge hle h).elim

private lemma hasStrictDerivAt_of_locally_const {K : Type} [NontriviallyNormedField K]
    {f : K → K} (hloc : ∀ x : K, ∀ᶠ y in 𝓝 x, f y = f x) (x : K) :
    HasStrictDerivAt f 0 x := by
  have hev : ∀ᶠ q : K × K in 𝓝 (x, x), f q.1 - f q.2 = 0 := by
    have h1 : ∀ᶠ q : K × K in 𝓝 (x, x), f q.1 = f x :=
      (continuous_fst.continuousAt (x := (x, x))).eventually (hloc x)
    have h2 : ∀ᶠ q : K × K in 𝓝 (x, x), f q.2 = f x :=
      (continuous_snd.continuousAt (x := (x, x))).eventually (hloc x)
    filter_upwards [h1, h2] with q hq1 hq2
    rw [hq1, hq2, sub_self]
  rw [hasStrictDerivAt_iff_hasStrictFDerivAt, hasStrictFDerivAt_iff_isLittleO]
  refine (Asymptotics.isLittleO_zero _ _).congr' ?_ (Eventually.of_forall fun _ => rfl)
  exact hev.mono fun q hq => by simp [hq]

private lemma padic_digit_lt (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) (n : ℕ) :
    z.appr (n + 1) / p ^ n < p := by
  have hlt : z.appr (n + 1) < p ^ (n + 1) := z.appr_lt (n + 1)
  rw [pow_succ] at hlt
  exact Nat.div_lt_of_lt_mul hlt

private lemma padic_appr_eq_iff (p : ℕ) [Fact p.Prime] (x y : ℤ_[p]) (n : ℕ) :
    x.appr n = y.appr n ↔ x - y ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  rw [← PadicInt.ker_toZModPow n, RingHom.mem_ker, map_sub, sub_eq_zero]
  change x.appr n = y.appr n ↔ ((x.appr n : ℕ) : ZMod (p ^ n)) = ((y.appr n : ℕ) : ZMod (p ^ n))
  rw [ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h; rw [h]
  · intro h
    rw [Nat.ModEq, Nat.mod_eq_of_lt (x.appr_lt n), Nat.mod_eq_of_lt (y.appr_lt n)] at h
    exact h

private lemma padic_appr_step (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) (n : ℕ) :
    z.appr (n + 1) = z.appr n + p ^ n * (z.appr (n + 1) / p ^ n) := by
  have hmod : z.appr (n + 1) % p ^ n = z.appr n := by
    have hcomp := congr_arg (fun φ : ℤ_[p] →+* ZMod (p ^ n) => φ z)
      (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n))
    simp only [RingHom.comp_apply] at hcomp
    change ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
        ((z.appr (n + 1) : ℕ) : ZMod (p ^ (n + 1))) = ((z.appr n : ℕ) : ZMod (p ^ n)) at hcomp
    rw [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ n))] at hcomp
    have hme : z.appr (n + 1) ≡ z.appr n [MOD p ^ n] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcomp
    rw [Nat.ModEq, Nat.mod_eq_of_lt (z.appr_lt n)] at hme
    exact hme
  have hd := Nat.div_add_mod (z.appr (n + 1)) (p ^ n)
  omega

private lemma padic_digit_eq_of_appr_eq (p : ℕ) [Fact p.Prime] (x y : ℤ_[p]) (k : ℕ)
    (heq : x.appr k = y.appr k) :
    ∀ n < k, x.appr (n + 1) / p ^ n = y.appr (n + 1) / p ^ n := by
  intro n hn
  have hmem : x - y ∈ Ideal.span {(p : ℤ_[p]) ^ k} := (padic_appr_eq_iff p x y k).mp heq
  have hmem' : x - y ∈ Ideal.span {(p : ℤ_[p]) ^ (n + 1)} :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (p : ℤ_[p]) (by omega)) hmem
  rw [(padic_appr_eq_iff p x y (n + 1)).mpr hmem']

private lemma padic_norm_digit_diff (p : ℕ) [Fact p.Prime] {a b : ℕ}
    (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    ‖((a : ℤ_[p]) - (b : ℤ_[p]))‖ = 1 := by
  have hnot_mem : ((a : ℤ_[p]) - (b : ℤ_[p])) ∉ Ideal.span {(p : ℤ_[p]) ^ 1} := by
    rw [← PadicInt.ker_toZModPow 1, RingHom.mem_ker, map_sub, sub_eq_zero,
      map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff, pow_one,
      Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact hne
  have hnot_le : ¬ ‖((a : ℤ_[p]) - (b : ℤ_[p]))‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) :=
    fun hle => hnot_mem ((PadicInt.norm_le_pow_iff_mem_span_pow _ 1).mp hle)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hgt : (p : ℝ) ^ (-(1 : ℤ)) < ‖((a : ℤ_[p]) - (b : ℤ_[p]))‖ := lt_of_not_ge hnot_le
  have hne0 : ((a : ℤ_[p]) - (b : ℤ_[p])) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hgt
    linarith [zpow_pos hp_pos (-(1 : ℤ))]
  have hv := PadicInt.norm_eq_zpow_neg_valuation hne0
  have hv0 : ((a : ℤ_[p]) - (b : ℤ_[p])).valuation = 0 := by
    by_contra hvn
    have hv1 : 1 ≤ ((a : ℤ_[p]) - (b : ℤ_[p])).valuation := by omega
    rw [hv] at hgt
    have hle_z : (p : ℝ) ^ (-(((a : ℤ_[p]) - (b : ℤ_[p])).valuation : ℤ)) ≤ (p : ℝ) ^ (-(1 : ℤ)) :=
      zpow_le_zpow_right₀ hp_gt1.le (by omega)
    linarith
  rw [hv, hv0]; simp

private lemma ultra_add_le_max_padicInt (p : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  change ‖(a : ℚ_[p]) + (b : ℚ_[p])‖ ≤ max ‖(a : ℚ_[p])‖ ‖(b : ℚ_[p])‖
  exact ultra_add_le_max (a : ℚ_[p]) (b : ℚ_[p])

private lemma ultra_add_eq_max_padicInt (p : ℕ) [Fact p.Prime] {a b : ℤ_[p]} (h : ‖b‖ < ‖a‖) :
    ‖a + b‖ = ‖a‖ := by
  change ‖(a : ℚ_[p]) + (b : ℚ_[p])‖ = ‖(a : ℚ_[p])‖
  exact ultra_add_eq_max_of_lt h

private noncomputable def padicSqMap (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] :=
  if hx : ‖x‖ ≤ 1 then
    let z : ℤ_[p] := ⟨x, hx⟩
    ((∑' n : ℕ, ((z.appr (n + 1) / p ^ n : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * n) : ℤ_[p]) : ℚ_[p])
  else 0

theorem OMA.solution : type_of% @OMA.S_mo_300489.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _
    obtain ⟨π, hπ0, hπ1⟩ := NormedField.exists_norm_lt_one K
    let f : ℕ → K → K := fun n x => if ‖x‖ ≤ ‖π‖ ^ n then 1 else 0
    refine ⟨f, ?_, ?_⟩
    · intro n x
      apply hasStrictDerivAt_of_locally_const
      intro y
      have hpos : 0 < ‖π‖ ^ n := pow_pos hπ0 n
      filter_upwards [Metric.ball_mem_nhds y hpos] with z hz
      have hdist : ‖z - y‖ < ‖π‖ ^ n := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hiff : ‖z‖ ≤ ‖π‖ ^ n ↔ ‖y‖ ≤ ‖π‖ ^ n := by
        constructor
        · intro hzle
          have hyz : y = z - (z - y) := by ring
          rw [hyz]
          exact (ultra_sub_le_max z (z - y)).trans (max_le hzle hdist.le)
        · intro hyle
          have hzy : z = y + (z - y) := by ring
          rw [hzy]
          exact (ultra_add_le_max y (z - y)).trans (max_le hyle hdist.le)
      simp only [f, hiff]
    · rw [linearIndependent_iff']
      intro s g hg i hi
      by_contra hne
      classical
      let S : Finset ℕ := s.filter fun j => g j ≠ 0
      have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
      let m : ℕ := S.min' hSne
      have hm_mem : m ∈ S := Finset.min'_mem S hSne
      have hm_s : m ∈ s := (Finset.mem_filter.mp hm_mem).1
      have hm_ne : g m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
      have heval := congr_fun hg (π ^ m)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
      rw [Finset.sum_eq_single m] at heval
      · have hfmm : f m (π ^ m) = 1 := by simp [f, norm_pow]
        rw [hfmm, mul_one] at heval
        exact hm_ne heval
      · intro j hj hjm
        by_cases hgj : g j = 0
        · simp [hgj]
        · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hj, hgj⟩
          have hlt : m < j := lt_of_le_of_ne (Finset.min'_le S j hjS) hjm.symm
          have hnorm_lt : ‖π‖ ^ j < ‖π‖ ^ m := pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 hlt
          have hfj : f j (π ^ m) = 0 := by simp only [f, norm_pow, if_neg (not_le_of_gt hnorm_lt)]
          rw [hfj, mul_zero]
      · intro hnot; exact (hnot hm_s).elim
  · intro K _ f hf x y
    exact is_const_of_deriv_eq_zero (fun z => (hf z).differentiableAt) (fun z => (hf z).deriv) x y
  · intro p _
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hnorm_p : ‖(p : ℤ_[p])‖ = (p : ℝ) ^ (-(1 : ℤ)) := by
      change ‖(p : ℚ_[p])‖ = (p : ℝ) ^ (-(1 : ℤ))
      simp [Padic.norm_p]
    have hsumm : ∀ z : ℤ_[p],
        Summable (fun n : ℕ => ((z.appr (n + 1) / p ^ n : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * n)) := by
      intro z
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((p : ℝ) ^ (-(2 : ℤ))) ^ n) ?_ ?_
      · exact summable_geometric_of_lt_one (by positivity) (by
          rw [zpow_neg, zpow_two]
          exact inv_lt_one_of_one_lt₀ (by nlinarith))
      · intro n
        calc ‖((z.appr (n + 1) / p ^ n : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * n)‖
            = ‖((z.appr (n + 1) / p ^ n : ℕ) : ℤ_[p])‖ * ‖(p : ℤ_[p])‖ ^ (2 * n) := by
              rw [norm_mul, norm_pow]
          _ ≤ 1 * ((p : ℝ) ^ (-(1 : ℤ))) ^ (2 * n) := by
              gcongr
              exact PadicInt.norm_le_one _
              exact hnorm_p.le
          _ = ((p : ℝ) ^ (-(2 : ℤ))) ^ n := by
              rw [one_mul, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
              congr 1; push_cast; ring
    have hiso : ∀ x y : ℚ_[p], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        ‖padicSqMap p x - padicSqMap p y‖ = ‖x - y‖ ^ 2 := by
      intro x y hx hy
      by_cases hxy : x = y
      · subst hxy; simp
      · let zx : ℤ_[p] := ⟨x, hx⟩
        let zy : ℤ_[p] := ⟨y, hy⟩
        have hzxy : zx - zy ≠ 0 := fun h0 => hxy (sub_eq_zero.mp (congr_arg Subtype.val h0))
        let k : ℕ := (zx - zy).valuation
        have hnorm_xy : ‖x - y‖ = (p : ℝ) ^ (-(k : ℤ)) := by
          change ‖zx - zy‖ = (p : ℝ) ^ (-(k : ℤ))
          exact PadicInt.norm_eq_zpow_neg_valuation hzxy
        have hmem_k : zx - zy ∈ Ideal.span {(p : ℤ_[p]) ^ k} :=
          (PadicInt.norm_le_pow_iff_mem_span_pow (zx - zy) k).mp
            (PadicInt.norm_eq_zpow_neg_valuation hzxy).le
        have hnmem_k1 : zx - zy ∉ Ideal.span {(p : ℤ_[p]) ^ (k + 1)} := by
          intro hm
          have hle := (PadicInt.norm_le_pow_iff_mem_span_pow (zx - zy) (k + 1)).mpr hm
          rw [PadicInt.norm_eq_zpow_neg_valuation hzxy] at hle
          have hlt : (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < (p : ℝ) ^ (-(k : ℤ)) :=
            zpow_lt_zpow_right₀ hp_gt1 (by omega)
          linarith
        have happr_eq : zx.appr k = zy.appr k := (padic_appr_eq_iff p zx zy k).mpr hmem_k
        have happr_ne : zx.appr (k + 1) ≠ zy.appr (k + 1) :=
          fun h => hnmem_k1 ((padic_appr_eq_iff p zx zy (k + 1)).mp h)
        have hd_lt : ∀ n < k, zx.appr (n + 1) / p ^ n = zy.appr (n + 1) / p ^ n :=
          padic_digit_eq_of_appr_eq p zx zy k happr_eq
        have hd_ne : zx.appr (k + 1) / p ^ k ≠ zy.appr (k + 1) / p ^ k := by
          intro heq
          apply happr_ne
          rw [padic_appr_step p zx k, padic_appr_step p zy k, happr_eq, heq]
        let diff : ℕ → ℤ_[p] := fun n =>
          (((zx.appr (n + 1) / p ^ n : ℕ) : ℤ_[p]) - ((zy.appr (n + 1) / p ^ n : ℕ) : ℤ_[p])) *
            (p : ℤ_[p]) ^ (2 * n)
        have hs_diff : Summable diff :=
          ((hsumm zx).sub (hsumm zy)).congr fun n => by simp only [diff]; ring
        have htsum_eq : padicSqMap p x - padicSqMap p y = ((∑' n : ℕ, diff n : ℤ_[p]) : ℚ_[p]) := by
          simp only [padicSqMap, dif_pos hx, dif_pos hy]
          rw [show (((∑' n, _ : ℤ_[p]) : ℚ_[p]) - ((∑' n, _ : ℤ_[p]) : ℚ_[p])) =
              (((∑' n, _ : ℤ_[p]) - (∑' n, _ : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) from rfl]
          congr 1
          rw [← (hsumm zx).tsum_sub (hsumm zy)]
          congr 1; funext n; simp only [diff]; ring
        have hsplit : ∑' n : ℕ, diff n = diff k + ∑' m : ℕ, diff (k + 1 + m) := by
          rw [← hs_diff.sum_add_tsum_nat_add (k + 1), Finset.sum_range_succ]
          have hpre : ∑ i ∈ Finset.range k, diff i = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [diff, hd_lt i (Finset.mem_range.mp hi)]
          rw [hpre, zero_add]
          congr 1; congr 1; funext m; congr 1; omega
        have hdk_norm : ‖diff k‖ = (p : ℝ) ^ (-(2 * k : ℤ)) := by
          simp only [diff, norm_mul, norm_pow]
          rw [padic_norm_digit_diff p (padic_digit_lt p zx k) (padic_digit_lt p zy k) hd_ne,
            one_mul, hnorm_p, ← zpow_natCast, ← zpow_mul]
          congr 1; push_cast; ring
        have htail_le : ‖∑' m : ℕ, diff (k + 1 + m)‖ ≤ (p : ℝ) ^ (-(2 * (k + 1) : ℤ)) := by
          have hterm : ∀ m : ℕ, ‖diff (k + 1 + m)‖ ≤ (p : ℝ) ^ (-(2 * (k + 1) : ℤ)) := by
            intro m
            simp only [diff, norm_mul, norm_pow]
            calc ‖((zx.appr (k + 1 + m + 1) / p ^ (k + 1 + m) : ℕ) : ℤ_[p]) -
                    ((zy.appr (k + 1 + m + 1) / p ^ (k + 1 + m) : ℕ) : ℤ_[p])‖ *
                    ‖(p : ℤ_[p])‖ ^ (2 * (k + 1 + m))
                ≤ 1 * ((p : ℝ) ^ (-(1 : ℤ))) ^ (2 * (k + 1 + m)) := by
                  gcongr
                  exact PadicInt.norm_le_one _
                  exact hnorm_p.le
              _ = (p : ℝ) ^ (-(2 * (k + 1 + m) : ℤ)) := by
                  rw [one_mul, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
              _ ≤ (p : ℝ) ^ (-(2 * (k + 1) : ℤ)) :=
                  zpow_le_zpow_right₀ hp_gt1.le (by omega)
          have hs_tail : Summable (fun m : ℕ => diff (k + 1 + m)) :=
            hs_diff.comp_injective fun _ _ h => by omega
          have hcl : IsClosed (Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(2 * (k + 1) : ℤ)))) :=
            Metric.isClosed_closedBall
          have htend : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, diff (k + 1 + m)) atTop
              (𝓝 (∑' m : ℕ, diff (k + 1 + m))) := hs_tail.hasSum.tendsto_sum_nat
          have hmem : ∀ N : ℕ, ∑ m ∈ Finset.range N, diff (k + 1 + m) ∈
              Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(2 * (k + 1) : ℤ))) := by
            intro N
            rw [Metric.mem_closedBall, dist_zero_right]
            induction N with
            | zero => simp; positivity
            | succ N ih =>
              rw [Finset.sum_range_succ]
              exact (ultra_add_le_max_padicInt p _ _).trans (max_le ih (hterm N))
          simpa [Metric.mem_closedBall, dist_zero_right] using
            hcl.mem_of_tendsto htend (Eventually.of_forall hmem)
        have htail_lt : ‖∑' m : ℕ, diff (k + 1 + m)‖ < ‖diff k‖ := by
          rw [hdk_norm]
          exact htail_le.trans_lt (zpow_lt_zpow_right₀ hp_gt1 (by omega))
        rw [htsum_eq]
        change ‖∑' n : ℕ, diff n‖ = ‖x - y‖ ^ 2
        rw [hsplit, ultra_add_eq_max_padicInt p htail_lt, hdk_norm, hnorm_xy,
          ← zpow_natCast, ← zpow_mul]
        congr 1; push_cast; ring
    refine ⟨padicSqMap p, ?_, ?_, hiso⟩
    · intro x
      by_cases hx : ‖x‖ ≤ 1
      · have hopen : {y : ℚ_[p] | ‖y‖ ≤ 1} ∈ 𝓝 x := by
          filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
          have hd : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          have hyx : y = x + (y - x) := by ring
          rw [hyx]
          exact (ultra_add_le_max x (y - x)).trans (max_le hx hd.le)
        rw [hasStrictDerivAt_iff_hasStrictFDerivAt, hasStrictFDerivAt_iff_isLittleO,
          Asymptotics.isLittleO_iff]
        intro c hc
        have h1 : ∀ᶠ q : ℚ_[p] × ℚ_[p] in 𝓝 (x, x), ‖q.1‖ ≤ 1 :=
          (continuous_fst.continuousAt (x := (x, x))).eventually hopen
        have h2 : ∀ᶠ q : ℚ_[p] × ℚ_[p] in 𝓝 (x, x), ‖q.2‖ ≤ 1 :=
          (continuous_snd.continuousAt (x := (x, x))).eventually hopen
        have h3 : ∀ᶠ q : ℚ_[p] × ℚ_[p] in 𝓝 (x, x), ‖q.1 - q.2‖ ≤ c := by
          have hc2 : 0 < c / 2 := half_pos hc
          have ha : ∀ᶠ q : ℚ_[p] × ℚ_[p] in 𝓝 (x, x), ‖q.1 - x‖ < c / 2 :=
            (continuous_fst.continuousAt (x := (x, x))).eventually (by
              filter_upwards [Metric.ball_mem_nhds x hc2] with y hy
              simpa [Metric.mem_ball, dist_eq_norm] using hy)
          have hb : ∀ᶠ q : ℚ_[p] × ℚ_[p] in 𝓝 (x, x), ‖q.2 - x‖ < c / 2 :=
            (continuous_snd.continuousAt (x := (x, x))).eventually (by
              filter_upwards [Metric.ball_mem_nhds x hc2] with y hy
              simpa [Metric.mem_ball, dist_eq_norm] using hy)
          filter_upwards [ha, hb] with q hqa hqb
          have hsub : q.1 - q.2 = (q.1 - x) - (q.2 - x) := by ring
          rw [hsub]
          calc ‖(q.1 - x) - (q.2 - x)‖ ≤ max ‖q.1 - x‖ ‖q.2 - x‖ := ultra_sub_le_max _ _
            _ ≤ c / 2 := max_le hqa.le hqb.le
            _ ≤ c := by linarith
        filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
        change ‖padicSqMap p q.1 - padicSqMap p q.2 - (q.1 - q.2) • (0 : ℚ_[p])‖ ≤ c * ‖q.1 - q.2‖
        rw [smul_zero, sub_zero, hiso q.1 q.2 hq1 hq2, sq]
        exact mul_le_mul_of_nonneg_right hq3 (norm_nonneg _)
      · have hxgt : 1 < ‖x‖ := lt_of_not_ge hx
        have hpos : 0 < ‖x‖ := lt_trans zero_lt_one hxgt
        have hopen : ∀ᶠ y : ℚ_[p] in 𝓝 x, 1 < ‖y‖ := by
          filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
          have hd : ‖y - x‖ < ‖x‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          have hyx : y = x + (y - x) := by ring
          rw [hyx, ultra_add_eq_max_of_lt hd]
          exact hxgt
        have hconst : ∀ᶠ y : ℚ_[p] in 𝓝 x, padicSqMap p y = 0 :=
          hopen.mono fun y hy => by simp [padicSqMap, not_le_of_gt hy]
        exact (hasStrictDerivAt_const x (0 : ℚ_[p])).congr_of_eventuallyEq (hconst.mono fun _ h => h.symm)
    · intro x hx y hy hxy
      have h0 : ‖x - y‖ ^ 2 = 0 := by rw [← hiso x y hx hy, hxy, sub_self, norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
