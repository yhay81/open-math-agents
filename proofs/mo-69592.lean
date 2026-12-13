import OMAStatements.S_mo_69592
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace OMA.S_mo_69592

open MeasureTheory Filter Topology

section PadicHaar

variable {p : ℕ} [hp : Fact p.Prime]

private def ballPow (p : ℕ) [Fact p.Prime] (k : ℕ) : Set ℤ_[p] :=
  {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ))}

private def annulus (p : ℕ) [Fact p.Prime] (k : ℕ) : Set ℤ_[p] :=
  ballPow p k \ ballPow p (k + 1)

private lemma isClosed_ballPow (k : ℕ) : IsClosed (ballPow p k) :=
  isClosed_le continuous_norm continuous_const

private lemma measurableSet_ballPow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (k : ℕ) :
    MeasurableSet (ballPow p k) :=
  (isClosed_ballPow k).measurableSet

private lemma measurableSet_annulus [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (k : ℕ) :
    MeasurableSet (annulus p k) :=
  (measurableSet_ballPow k).diff (measurableSet_ballPow (k + 1))

private lemma mem_ballPow_iff_toZModPow_eq_zero (k : ℕ) (x : ℤ_[p]) :
    x ∈ ballPow p k ↔ PadicInt.toZModPow k x = 0 := by
  change ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ↔ PadicInt.toZModPow k x = 0
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow k, RingHom.mem_ker]

private lemma measure_ballPow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (k : ℕ) :
    μ (ballPow p k) = ((p : ENNReal) ^ k)⁻¹ := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  let fiber : ZMod (p ^ k) → Set ℤ_[p] := fun r => (PadicInt.toZModPow k) ⁻¹' {r}
  have hfiber_eq : ∀ r : ZMod (p ^ k),
      fiber r = (fun x : ℤ_[p] => x + (-(r.val : ℤ_[p]))) ⁻¹' ballPow p k := by
    intro r
    ext x
    simp only [fiber, Set.mem_preimage, Set.mem_singleton_iff, mem_ballPow_iff_toZModPow_eq_zero,
      map_add, map_neg, map_natCast, ZMod.natCast_zmod_val, add_neg_eq_zero]
  have hfiber_meas : ∀ r : ZMod (p ^ k), MeasurableSet (fiber r) := by
    intro r
    rw [hfiber_eq]
    exact ((isClosed_ballPow k).preimage (continuous_id.add continuous_const)).measurableSet
  have hfiber_val : ∀ r : ZMod (p ^ k), μ (fiber r) = μ (ballPow p k) := by
    intro r
    rw [hfiber_eq]
    exact MeasureTheory.measure_preimage_add_right μ _ _
  have huniv : (⋃ r ∈ (Finset.univ : Finset (ZMod (p ^ k))), fiber r) = Set.univ := by
    ext x
    simp [fiber]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (ZMod (p ^ k))) : Set (ZMod (p ^ k))) fiber := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  have hsum : μ Set.univ = ∑ r : ZMod (p ^ k), μ (fiber r) := by
    rw [← huniv, measure_biUnion_finset hdisj (fun r _ => hfiber_meas r)]
  rw [measure_univ] at hsum
  simp only [hfiber_val, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_pow] at hsum
  have hne0 : ((p : ENNReal) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.out.ne_zero)
  have hneTop : ((p : ENNReal) ^ k) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  calc
    μ (ballPow p k) = ((p : ENNReal) ^ k)⁻¹ * (((p : ENNReal) ^ k) * μ (ballPow p k)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hneTop, one_mul]
    _ = ((p : ENNReal) ^ k)⁻¹ := by rw [← hsum, mul_one]

private lemma measureReal_ballPow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (k : ℕ) :
    μ.real (ballPow p k) = ((p : ℝ)⁻¹) ^ k := by
  rw [Measure.real, measure_ballPow μ k, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, inv_pow]

private lemma ballPow_subset_succ (k : ℕ) : ballPow p (k + 1) ⊆ ballPow p k := by
  intro x hx
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hle : (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_le_zpow_iff_right₀ hp1]
    omega
  exact hx.trans hle

private lemma measureReal_annulus [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (k : ℕ) :
    μ.real (annulus p k) = (1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ k := by
  rw [annulus, measureReal_sdiff (ballPow_subset_succ k) (measurableSet_ballPow (k + 1)),
    measureReal_ballPow μ k, measureReal_ballPow μ (k + 1), pow_succ]
  ring

private lemma zero_mem_ballPow (k : ℕ) : (0 : ℤ_[p]) ∈ ballPow p k := by
  change ‖(0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ))
  rw [norm_zero]
  exact zpow_nonneg (Nat.cast_nonneg (α := ℝ) p) _

private lemma measure_singleton_zero [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    μ ({0} : Set ℤ_[p]) = 0 := by
  have hle : ∀ k : ℕ, μ ({0} : Set ℤ_[p]) ≤ ((p : ENNReal) ^ k)⁻¹ := by
    intro k
    rw [← measure_ballPow μ k]
    apply measure_mono
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact zero_mem_ballPow k
  have hreal_le : ∀ k : ℕ, (μ ({0} : Set ℤ_[p])).toReal ≤ ((p : ℝ)⁻¹) ^ k := by
    intro k
    have h := ENNReal.toReal_mono (by
      rw [← measure_ballPow μ k]
      exact measure_ne_top μ _) (hle k)
    simpa [ENNReal.toReal_inv, ENNReal.toReal_pow, inv_pow] using h
  have htend : Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) atTop (nhds 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
    rw [inv_lt_one_iff₀]
    right
    exact_mod_cast hp.out.one_lt
  have htoReal : (μ ({0} : Set ℤ_[p])).toReal = 0 := by
    apply le_antisymm
    · exact ge_of_tendsto htend (Eventually.of_forall hreal_le)
    · exact ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right (measure_ne_top μ _)

private lemma norm_eq_on_annulus (k : ℕ) {x : ℤ_[p]} (hx : x ∈ annulus p k) :
    ‖x‖ = ((p : ℝ)⁻¹) ^ k := by
  rcases hx with ⟨hle, hnot⟩
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    exact hnot (zero_mem_ballPow (k + 1))
  have hv_ge : k ≤ x.valuation := (PadicInt.norm_le_pow_iff_le_valuation x hx0 k).mp hle
  have hv_lt : ¬ k + 1 ≤ x.valuation := by
    intro hge
    exact hnot ((PadicInt.norm_le_pow_iff_le_valuation x hx0 (k + 1)).mpr hge)
  have hval : x.valuation = k := by omega
  rw [PadicInt.norm_eq_zpow_neg_valuation hx0, hval, zpow_neg, zpow_natCast, inv_pow]

private lemma pairwise_disjoint_annulus : Pairwise (Function.onFun Disjoint (annulus p)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (by omega)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  have hle_j : ballPow p j ⊆ ballPow p (i + 1) := by
    intro y hy
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hpow : (p : ℝ) ^ (-(j : ℤ)) ≤ (p : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
      rw [zpow_le_zpow_iff_right₀ hp1]
      omega
    exact hy.trans hpow
  exact hxi.2 (hle_j hxj.1)

private lemma iUnion_annulus : (⋃ k : ℕ, annulus p k) = ({0} : Set ℤ_[p])ᶜ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk⟩ h0
    subst h0
    exact hk.2 (zero_mem_ballPow (k + 1))
  · intro hx0
    refine ⟨x.valuation, ?_, ?_⟩
    · exact (PadicInt.norm_le_pow_iff_le_valuation x hx0 x.valuation).mpr le_rfl
    · intro hle
      have := (PadicInt.norm_le_pow_iff_le_valuation x hx0 (x.valuation + 1)).mp hle
      omega

private lemma integral_norm_pow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (n : ℕ) :
    ∫ x : ℤ_[p], ‖x‖ ^ n ∂μ = (p : ℝ) ^ n / ∑ j ∈ Finset.range (n + 1), (p : ℝ) ^ j := by
  have hint : Integrable (fun x : ℤ_[p] => ‖x‖ ^ n) μ := by
    refine Integrable.of_bound (continuous_norm.pow n).aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg x) n)]
    exact pow_le_one₀ (norm_nonneg x) (PadicInt.norm_le_one x)
  have hcompl : ∫ x : ℤ_[p], ‖x‖ ^ n ∂μ = ∫ x in ({0} : Set ℤ_[p])ᶜ, ‖x‖ ^ n ∂μ := by
    rw [setIntegral_compl (measurableSet_singleton 0) hint,
      setIntegral_measure_zero _ (measure_singleton_zero μ), sub_zero]
  rw [hcompl, ← iUnion_annulus,
    integral_iUnion (fun k => measurableSet_annulus k) pairwise_disjoint_annulus hint.integrableOn]
  have hterm : ∀ k : ℕ,
      ∫ x in annulus p k, ‖x‖ ^ n ∂μ =
        (1 - (p : ℝ)⁻¹) * (((p : ℝ)⁻¹) ^ (n + 1)) ^ k := by
    intro k
    have hcongr : Set.EqOn (fun x : ℤ_[p] => ‖x‖ ^ n)
        (fun _ => (((p : ℝ)⁻¹) ^ k) ^ n) (annulus p k) := by
      intro x hx
      dsimp only
      rw [norm_eq_on_annulus k hx]
    rw [setIntegral_congr_fun (measurableSet_annulus k) hcongr, setIntegral_const,
      smul_eq_mul, measureReal_annulus μ k]
    rw [← pow_mul, ← pow_mul, mul_comm k n]
    have : (1 - (p : ℝ)⁻¹) * (p : ℝ)⁻¹ ^ k * (p : ℝ)⁻¹ ^ (n * k) =
        (1 - (p : ℝ)⁻¹) * (p : ℝ)⁻¹ ^ ((n + 1) * k) := by
      rw [add_mul, one_mul, pow_add]
      ring
    exact this
  simp_rw [hterm]
  rw [tsum_mul_left]
  have hlt1 : ((p : ℝ)⁻¹) ^ (n + 1) < 1 := by
    apply pow_lt_one₀ (inv_nonneg.mpr (Nat.cast_nonneg p)) _ (Nat.succ_ne_zero n)
    rw [inv_lt_one_iff₀]
    right
    exact_mod_cast hp.out.one_lt
  rw [tsum_geometric_of_lt_one (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) _) hlt1]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hsub_ne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1.ne'
  have hgeom : (∑ j ∈ Finset.range (n + 1), (p : ℝ) ^ j) * ((p : ℝ) - 1) = (p : ℝ) ^ (n + 1) - 1 :=
    geom_sum_mul (p : ℝ) (n + 1)
  have hsum_pos : (0 : ℝ) < ∑ j ∈ Finset.range (n + 1), (p : ℝ) ^ j := by
    apply Finset.sum_pos
    · intro j _
      exact pow_pos hp_pos j
    · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  have hdenom_ne : 1 - (p : ℝ)⁻¹ ^ (n + 1) ≠ 0 := sub_ne_zero.mpr hlt1.ne'
  have hpow_ne : (p : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hp_ne
  rw [eq_div_iff hsum_pos.ne']
  have h1 : (1 - (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹ ^ (n + 1))⁻¹ =
      ((p : ℝ) ^ n * ((p : ℝ) - 1)) / ((p : ℝ) ^ (n + 1) - 1) := by
    rw [eq_div_iff (sub_ne_zero.mpr (one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero n)).ne')]
    have hinv : (1 - (p : ℝ)⁻¹ ^ (n + 1)) * (p : ℝ) ^ (n + 1) = (p : ℝ) ^ (n + 1) - 1 := by
      rw [sub_mul, one_mul, inv_pow, inv_mul_cancel₀ hpow_ne]
    calc
      (1 - (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹ ^ (n + 1))⁻¹ * ((p : ℝ) ^ (n + 1) - 1)
        = (1 - (p : ℝ)⁻¹) * ((1 - (p : ℝ)⁻¹ ^ (n + 1))⁻¹ *
            ((1 - (p : ℝ)⁻¹ ^ (n + 1)) * (p : ℝ) ^ (n + 1))) := by rw [← hinv]; ring
      _ = (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (n + 1) := by
          rw [← mul_assoc ((1 - (p : ℝ)⁻¹ ^ (n + 1))⁻¹), inv_mul_cancel₀ hdenom_ne,
            one_mul]
      _ = (p : ℝ) ^ n * ((p : ℝ) - 1) := by
          rw [pow_succ, sub_mul, one_mul, mul_comm ((p : ℝ)⁻¹), mul_assoc,
            mul_inv_cancel₀ hp_ne, mul_one]
          ring
  rw [h1, div_mul_eq_mul_div, mul_comm ((p : ℝ) ^ n * _), ← mul_assoc,
    mul_comm (∑ j ∈ Finset.range (n + 1), (p : ℝ) ^ j), mul_assoc,
    hgeom, mul_div_cancel_right₀ _ (sub_ne_zero.mpr (one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero n)).ne')]

private lemma integral_sq_sub_one [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (hp2 : p ≠ 2) (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    ∫ x : ℤ_[p], ‖x ^ 2 - 1‖ ∂μ = ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
  have hint : Integrable (fun x : ℤ_[p] => ‖x ^ 2 - 1‖) μ := by
    refine Integrable.of_bound ((continuous_pow 2).sub continuous_const).norm.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact PadicInt.norm_le_one (x ^ 2 - 1)
  have hint_norm : Integrable (fun x : ℤ_[p] => ‖x‖) μ := by
    refine Integrable.of_bound continuous_norm.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact PadicInt.norm_le_one x
  -- Compute ∫_{ballPow p 1} ‖y‖ dμ = 1 / (p * (p + 1))
  have hint_ball1 : ∫ y in ballPow p 1, ‖y‖ ∂μ = 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
    have htotal : ∫ y : ℤ_[p], ‖y‖ ∂μ = (p : ℝ) / ((p : ℝ) + 1) := by
      have h := integral_norm_pow μ 1
      simpa [Finset.sum_range_succ, add_comm] using h
    have hcompl : (ballPow p 1)ᶜ = annulus p 0 := by
      ext y
      simp only [Set.mem_compl_iff, annulus, Set.mem_sdiff, ballPow, Nat.cast_zero, neg_zero,
        zpow_zero, Set.mem_ofPred_eq, PadicInt.norm_le_one, zero_add, true_and]
    have hann0 : ∫ y in annulus p 0, ‖y‖ ∂μ = 1 - (p : ℝ)⁻¹ := by
      have hcongr : Set.EqOn (fun y : ℤ_[p] => ‖y‖) (fun _ => (1 : ℝ)) (annulus p 0) := by
        intro y hy
        simpa using norm_eq_on_annulus 0 hy
      rw [setIntegral_congr_fun (measurableSet_annulus 0) hcongr, setIntegral_const,
        smul_eq_mul, mul_one, measureReal_annulus μ 0]
      simp
    have hsplit : (∫ y in ballPow p 1, ‖y‖ ∂μ) + (∫ y in (ballPow p 1)ᶜ, ‖y‖ ∂μ) =
        ∫ y : ℤ_[p], ‖y‖ ∂μ :=
      integral_add_compl (measurableSet_ballPow 1) hint_norm
    rw [hcompl, hann0, htotal] at hsplit
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
    have hval : ∫ y in ballPow p 1, ‖y‖ ∂μ = (p : ℝ) / ((p : ℝ) + 1) - (1 - (p : ℝ)⁻¹) := by
      linarith
    rw [hval]
    field_simp
    ring
  have htoZMod_eq_zero_iff : ∀ x : ℤ_[p], PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
    intro x
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, PadicInt.isUnit_iff]
    constructor
    · intro hne
      exact lt_of_le_of_ne (PadicInt.norm_le_one x) hne
    · intro hlt
      exact hlt.ne
  have hmem_ball1 : ∀ x : ℤ_[p], x ∈ ballPow p 1 ↔ PadicInt.toZMod x = 0 := by
    intro x
    rw [htoZMod_eq_zero_iff]
    change ‖x‖ ≤ (p : ℝ) ^ (-(1 : ℕ) : ℤ) ↔ ‖x‖ < 1
    rw [PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
    simp
  -- Partition ℤ_[p] into fibers of PadicInt.toZMod : ℤ_[p] →+* ZMod p
  let fiber : ZMod p → Set ℤ_[p] := fun r => PadicInt.toZMod ⁻¹' {r}
  have hfiber_eq : ∀ r : ZMod p,
      fiber r = (fun x : ℤ_[p] => x + (-(r.val : ℤ_[p]))) ⁻¹' ballPow p 1 := by
    intro r
    ext x
    simp only [fiber, Set.mem_preimage, Set.mem_singleton_iff, hmem_ball1,
      map_add, map_neg, map_natCast, ZMod.natCast_zmod_val, add_neg_eq_zero]
  have hfiber_meas : ∀ r : ZMod p, MeasurableSet (fiber r) := by
    intro r
    rw [hfiber_eq]
    exact ((isClosed_ballPow 1).preimage (continuous_id.add continuous_const)).measurableSet
  have hfiber_real : ∀ r : ZMod p, μ.real (fiber r) = (p : ℝ)⁻¹ := by
    intro r
    rw [hfiber_eq, Measure.real, MeasureTheory.measure_preimage_add_right μ _ _,
      ← Measure.real, measureReal_ballPow μ 1, pow_one]
  have huniv : (⋃ r ∈ (Finset.univ : Finset (ZMod p)), fiber r) = Set.univ := by
    ext x
    simp [fiber]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)) fiber := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  rw [← setIntegral_univ, ← huniv,
    integral_biUnion_finset Finset.univ (fun r _ => hfiber_meas r) hdisj
      (fun r _ => hint.integrableOn)]
  -- Helper: if toZMod z ≠ 0 then ‖z‖ = 1
  have hnorm_one_of_toZMod_ne : ∀ z : ℤ_[p], PadicInt.toZMod z ≠ 0 → ‖z‖ = 1 := by
    intro z hz
    apply le_antisymm (PadicInt.norm_le_one z)
    by_contra hlt
    push Not at hlt
    exact hz ((htoZMod_eq_zero_iff z).mpr hlt)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.out.two_le
    exact hp2 (le_antisymm hle hge)
  have h1_ne_neg1 : (1 : ZMod p) ≠ (-1 : ZMod p) := by
    intro h
    apply h2_ne
    calc
      (2 : ZMod p) = 1 + 1 := by ring
      _ = 1 + (-1) := by nth_rw 2 [h]
      _ = 0 := by ring
  -- Integral on fiber 1
  have hf1 : ∫ x in fiber 1, ‖x ^ 2 - 1‖ ∂μ = 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
    have hcongr : Set.EqOn (fun x : ℤ_[p] => ‖x ^ 2 - 1‖) (fun x => ‖x - 1‖) (fiber 1) := by
      intro x hx
      have hx1 : PadicInt.toZMod x = 1 := hx
      have hxp1 : PadicInt.toZMod (x + 1) ≠ 0 := by
        rw [map_add, hx1, map_one]
        simpa [one_add_one_eq_two] using h2_ne
      have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
      dsimp only
      rw [hfac, norm_mul, hnorm_one_of_toZMod_ne (x + 1) hxp1, mul_one]
    rw [setIntegral_congr_fun (hfiber_meas 1) hcongr]
    have hfib1 : fiber 1 = (fun x : ℤ_[p] => x + (-1 : ℤ_[p])) ⁻¹' ballPow p 1 := by
      ext x
      simp only [fiber, Set.mem_preimage, Set.mem_singleton_iff, hmem_ball1,
        map_add, map_neg, map_one, add_neg_eq_zero]
    rw [hfib1]
    have hsub : (fun x : ℤ_[p] => ‖x - 1‖) = fun x => ‖x + (-1 : ℤ_[p])‖ := by
      funext x; rw [sub_eq_add_neg]
    have hmeas1 : MeasurableSet ((fun x : ℤ_[p] => x + (-1 : ℤ_[p])) ⁻¹' ballPow p 1) :=
      ((isClosed_ballPow 1).preimage (continuous_id.add continuous_const)).measurableSet
    rw [hsub, ← integral_indicator hmeas1]
    have hind : (fun x : ℤ_[p] => Set.indicator ((fun y => y + (-1 : ℤ_[p])) ⁻¹' ballPow p 1)
        (fun y => ‖y + (-1 : ℤ_[p])‖) x) =
        fun x => Set.indicator (ballPow p 1) (fun y => ‖y‖) (x + (-1 : ℤ_[p])) := by
      funext x
      by_cases hx : x + (-1 : ℤ_[p]) ∈ ballPow p 1
      · simp [Set.indicator_of_mem, hx]
      · simp [Set.indicator_of_notMem, hx]
    rw [hind, integral_add_right_eq_self, integral_indicator (measurableSet_ballPow 1)]
    exact hint_ball1
  -- Integral on fiber (-1)
  have hfn1 : ∫ x in fiber (-1), ‖x ^ 2 - 1‖ ∂μ = 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
    have hcongr : Set.EqOn (fun x : ℤ_[p] => ‖x ^ 2 - 1‖) (fun x => ‖x + 1‖) (fiber (-1)) := by
      intro x hx
      have hxn1 : PadicInt.toZMod x = -1 := hx
      have hxm1 : PadicInt.toZMod (x - 1) ≠ 0 := by
        rw [map_sub, hxn1, map_one]
        intro h0
        apply h2_ne
        have : (-1 : ZMod p) - 1 = -(2 : ZMod p) := by ring
        rw [this] at h0
        exact neg_eq_zero.mp h0
      have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
      dsimp only
      rw [hfac, norm_mul, hnorm_one_of_toZMod_ne (x - 1) hxm1, one_mul]
    rw [setIntegral_congr_fun (hfiber_meas (-1)) hcongr]
    have hfibn1 : fiber (-1) = (fun x : ℤ_[p] => x + (1 : ℤ_[p])) ⁻¹' ballPow p 1 := by
      ext x
      simp only [fiber, Set.mem_preimage, Set.mem_singleton_iff, hmem_ball1,
        map_add, map_one, add_eq_zero_iff_eq_neg]
    have hmeasn1 : MeasurableSet ((fun x : ℤ_[p] => x + (1 : ℤ_[p])) ⁻¹' ballPow p 1) :=
      ((isClosed_ballPow 1).preimage (continuous_id.add continuous_const)).measurableSet
    rw [hfibn1, ← integral_indicator hmeasn1]
    have hind : (fun x : ℤ_[p] => Set.indicator ((fun y => y + (1 : ℤ_[p])) ⁻¹' ballPow p 1)
        (fun y => ‖y + (1 : ℤ_[p])‖) x) =
        fun x => Set.indicator (ballPow p 1) (fun y => ‖y‖) (x + (1 : ℤ_[p])) := by
      funext x
      by_cases hx : x + (1 : ℤ_[p]) ∈ ballPow p 1
      · simp [Set.indicator_of_mem, hx]
      · simp [Set.indicator_of_notMem, hx]
    rw [hind, integral_add_right_eq_self, integral_indicator (measurableSet_ballPow 1)]
    exact hint_ball1
  -- Integral on fiber r for r ≠ 1, r ≠ -1
  have hfo : ∀ r : ZMod p, r ≠ 1 → r ≠ -1 → ∫ x in fiber r, ‖x ^ 2 - 1‖ ∂μ = (p : ℝ)⁻¹ := by
    intro r hr1 hrn1
    have hcongr : Set.EqOn (fun x : ℤ_[p] => ‖x ^ 2 - 1‖) (fun _ => (1 : ℝ)) (fiber r) := by
      intro x hx
      have hxr : PadicInt.toZMod x = r := hx
      apply hnorm_one_of_toZMod_ne
      rw [map_sub, map_pow, map_one, hxr, sub_ne_zero]
      intro hsq
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact hr1 h
      · exact hrn1 h
    rw [setIntegral_congr_fun (hfiber_meas r) hcongr, setIntegral_const, smul_eq_mul, mul_one,
      hfiber_real r]
  -- Split sum over ZMod p into {1, -1} and the remaining p - 2 elements
  let S : Finset (ZMod p) := {1, -1}
  have hS_sub : S ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hS_sub]
  have hS_sum : ∑ r ∈ S, ∫ x in fiber r, ‖x ^ 2 - 1‖ ∂μ =
      1 / ((p : ℝ) * ((p : ℝ) + 1)) + 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
    rw [Finset.sum_pair h1_ne_neg1, hf1, hfn1]
  have hrest_sum : ∑ r ∈ Finset.univ \ S, ∫ x in fiber r, ‖x ^ 2 - 1‖ ∂μ =
      ((p : ℝ) - 2) * (p : ℝ)⁻¹ := by
    have hterm : ∀ r ∈ Finset.univ \ S, ∫ x in fiber r, ‖x ^ 2 - 1‖ ∂μ = (p : ℝ)⁻¹ := by
      intro r hr
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hr
      exact hfo r hr.1 hr.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ \ S).card = p - 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
        Finset.card_pair h1_ne_neg1]
    rw [hcard, Nat.cast_sub hp.out.two_le, Nat.cast_ofNat]
  rw [hS_sum, hrest_sum]
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end PadicHaar

private lemma real_avg_abs_pow (n : ℕ) :
    (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), |x| ^ n = 1 / ((n : ℝ) + 1) := by
  have hsplit : (∫ x in (-1 : ℝ)..(0 : ℝ), |x| ^ n) + (∫ x in (0 : ℝ)..(1 : ℝ), |x| ^ n) =
      ∫ x in (-1 : ℝ)..(1 : ℝ), |x| ^ n :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_abs.pow n).intervalIntegrable (μ := volume) (-1) 0)
      ((continuous_abs.pow n).intervalIntegrable (μ := volume) 0 1)
  rw [← hsplit]
  have hpos : ∫ x in (0 : ℝ)..(1 : ℝ), |x| ^ n = 1 / ((n : ℝ) + 1) := by
    have hcongr : Set.EqOn (fun x : ℝ => |x| ^ n) (fun x : ℝ => x ^ n) (Set.uIcc 0 1) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      dsimp only
      rw [abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr hcongr, integral_pow]
    simp
  have hneg : ∫ x in (-1 : ℝ)..(0 : ℝ), |x| ^ n = 1 / ((n : ℝ) + 1) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun x : ℝ => |x| ^ n) (a := (-1 : ℝ)) (b := 0)
    simp only [abs_neg, neg_zero, neg_neg] at hcomp
    rw [hcomp]
    exact hpos
  rw [hneg, hpos]
  ring

private lemma real_avg_sq_sub_one :
    (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), |x ^ 2 - 1| = 2 / 3 := by
  have hcongr : Set.EqOn (fun x : ℝ => |x ^ 2 - 1|) (fun x : ℝ => 1 - x ^ 2) (Set.uIcc (-1) 1) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hle : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    dsimp only
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub intervalIntegrable_const ((continuous_pow 2).intervalIntegrable (μ := volume) _ _),
    intervalIntegral.integral_const, integral_pow]
  norm_num

private lemma part1 (f : Polynomial ℤ) :
    ∃ R : ℝ → ℝ,
      (∀ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
        (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ],
        ∫ x : ℤ_[p], Polynomial.aeval ‖x‖ f ∂μ = R (p : ℝ)) ∧
      Filter.Tendsto R (nhds 1)
        (nhds ((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), Polynomial.aeval |x| f)) := by
  let R : ℝ → ℝ := fun t =>
    ∑ n ∈ f.support, (f.coeff n : ℝ) * (t ^ n / ∑ j ∈ Finset.range (n + 1), t ^ j)
  refine ⟨R, ?_, ?_⟩
  · intro p _ _ _ μ _ _
    have haeval : ∀ x : ℤ_[p],
        Polynomial.aeval ‖x‖ f = ∑ n ∈ f.support, (f.coeff n : ℝ) * ‖x‖ ^ n := by
      intro x
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      simp [Polynomial.sum_def]
    simp_rw [haeval]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul, integral_norm_pow μ n]
    · intro n _
      refine Integrable.of_bound
        (continuous_const.mul (continuous_norm.pow n)).aestronglyMeasurable |(f.coeff n : ℝ)| ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg x) n)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (norm_nonneg x) (PadicInt.norm_le_one x))
  · have haeval_real : ∀ x : ℝ,
        Polynomial.aeval |x| f = ∑ n ∈ f.support, (f.coeff n : ℝ) * |x| ^ n := by
      intro x
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      simp [Polynomial.sum_def]
    simp_rw [haeval_real]
    have hsum_int : ∫ x in (-1 : ℝ)..(1 : ℝ), ∑ n ∈ f.support, (f.coeff n : ℝ) * |x| ^ n =
        ∑ n ∈ f.support, ∫ x in (-1 : ℝ)..(1 : ℝ), (f.coeff n : ℝ) * |x| ^ n :=
      intervalIntegral.integral_finsetSum (fun n _ =>
        (continuous_const.mul (continuous_abs.pow n)).intervalIntegrable (μ := volume) (-1) 1)
    rw [hsum_int, Finset.mul_sum]
    have htarget : (∑ n ∈ f.support, (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ),
        (f.coeff n : ℝ) * |x| ^ n) =
        ∑ n ∈ f.support, (f.coeff n : ℝ) * (1 / ((n : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc,
        real_avg_abs_pow n]
    rw [htarget]
    refine tendsto_finsetSum f.support fun n _ => ?_
    refine Tendsto.const_mul (f.coeff n : ℝ) ?_
    have hden : ∑ j ∈ Finset.range (n + 1), (1 : ℝ) ^ j = (n : ℝ) + 1 := by
      simp
    have hcont : ContinuousAt (fun t : ℝ => t ^ n / ∑ j ∈ Finset.range (n + 1), t ^ j) 1 := by
      refine (continuous_pow n).continuousAt.div
        (continuous_finsetSum _ fun j _ => continuous_pow j).continuousAt ?_
      rw [hden]
      positivity
    simpa [hden] using hcont.tendsto

end OMA.S_mo_69592

theorem OMA.solution : type_of% @OMA.S_mo_69592.main := by
  refine ⟨OMA.S_mo_69592.part1, ?_, ?_, OMA.S_mo_69592.real_avg_sq_sub_one, by norm_num⟩
  · intro p _ hp2 _ _ μ _ _
    exact OMA.S_mo_69592.integral_sq_sub_one hp2 μ
  · have hcont : ContinuousAt (fun t : ℝ => (t - 1) / (t + 1)) 1 :=
      (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
        (by norm_num)
    simpa using hcont.tendsto
