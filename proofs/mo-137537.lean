import OMAStatements.S_mo_137537
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Proof of the drift-independent H¹ energy estimate and uniqueness for elliptic
advection-diffusion equations with divergence-free drift:
1. For the 1D Dirichlet problem on `[0, L]`, FTC on `u₀ c² / 2` cancels the drift integral
   `∫_0^L (u₀ c') c = 0`, FTC on `c' c` combined with the PDE yields the exact energy
   identity `∫ (c')² + a₁ ∫ c² = ∫ ρ c`, Young's inequality gives the drift-independent
   `H¹` bound, and continuity of `c²` gives uniqueness when `ρ = 0`.
2. In the abstract variational formulation, skew-symmetry `b c c = 0` eliminates the drift
   term directly and completing the square in `a₁ n₀(c) - M` yields the bound.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_137537.main := by
  constructor
  · intro L a₁ u₀ c c' c'' ρ hL ha₁ hc hc' hcont_c' hcont_c'' hcont_rho hpde hbc0 hbcL
    have hcont_c : ContinuousOn c (Set.Icc (0 : ℝ) L) := fun x hx =>
      (hc x hx).continuousAt.continuousWithinAt
    have hint_c2 : IntervalIntegrable (fun x => (c x) ^ 2) volume 0 L :=
      (hcont_c.pow 2).intervalIntegrable_of_Icc (μ := volume) hL
    have hint_c'2 : IntervalIntegrable (fun x => (c' x) ^ 2) volume 0 L :=
      (hcont_c'.pow 2).intervalIntegrable_of_Icc (μ := volume) hL
    have hint_rho2 : IntervalIntegrable (fun x => (ρ x) ^ 2) volume 0 L :=
      (hcont_rho.pow 2).intervalIntegrable_of_Icc (μ := volume) hL
    have hint_rhoc : IntervalIntegrable (fun x => ρ x * c x) volume 0 L :=
      (hcont_rho.mul hcont_c).intervalIntegrable_of_Icc (μ := volume) hL
    have hint_drift : IntervalIntegrable (fun x => (u₀ * c' x) * c x) volume 0 L :=
      ((continuousOn_const.mul hcont_c').mul hcont_c).intervalIntegrable_of_Icc (μ := volume) hL
    have hint_c''c : IntervalIntegrable (fun x => c'' x * c x) volume 0 L :=
      (hcont_c''.mul hcont_c).intervalIntegrable_of_Icc (μ := volume) hL
    -- (1) Drift cancellation via FTC on u₀ * (c x)^2 / 2
    have hdrift_zero : (∫ x in (0 : ℝ)..L, (u₀ * c' x) * c x) = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => u₀ * (c x) ^ 2 / 2) (f' := fun x => (u₀ * c' x) * c x)
        (a := 0) (b := L)
        (fun x hx => by
          rw [Set.uIcc_of_le hL] at hx
          have h1 : HasDerivAt (fun t => u₀ * (c t) ^ 2 / 2)
              (u₀ * (2 * c x ^ (2 - 1) * c' x) / 2) x :=
            (((hc x hx).pow 2).const_mul u₀).div_const 2
          have heq : u₀ * (2 * c x ^ (2 - 1) * c' x) / 2 = (u₀ * c' x) * c x := by
            norm_num; ring
          rwa [heq] at h1)
        hint_drift
      rw [hftc, hbc0, hbcL]
      ring
    -- (2) Exact energy identity via FTC on c' * c
    have henergy :
        (∫ x in (0 : ℝ)..L, (c' x) ^ 2) + a₁ * (∫ x in (0 : ℝ)..L, (c x) ^ 2) =
          ∫ x in (0 : ℝ)..L, ρ x * c x := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => c' x * c x) (f' := fun x => c'' x * c x + (c' x) ^ 2)
        (a := 0) (b := L)
        (fun x hx => by
          rw [Set.uIcc_of_le hL] at hx
          have h1 : HasDerivAt (fun t => c' t * c t) (c'' x * c x + c' x * c' x) x :=
            (hc' x hx).mul (hc x hx)
          have heq : c'' x * c x + c' x * c' x = c'' x * c x + (c' x) ^ 2 := by ring
          rwa [heq] at h1)
        (hint_c''c.add hint_c'2)
      rw [hbc0, hbcL, mul_zero, mul_zero, sub_self] at hftc
      have hcongr :
          (∫ x in (0 : ℝ)..L, c'' x * c x + (c' x) ^ 2) =
            ∫ x in (0 : ℝ)..L,
              ((u₀ * c' x) * c x + a₁ * (c x) ^ 2 - ρ x * c x + (c' x) ^ 2) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hL] at hx
        have hpx := hpde x hx
        linarith [show c'' x * c x = (u₀ * c' x + a₁ * c x - ρ x) * c x by
          congr 1; linarith]
      rw [hcongr] at hftc
      have hsplit :
          (∫ x in (0 : ℝ)..L,
              ((u₀ * c' x) * c x + a₁ * (c x) ^ 2 - ρ x * c x + (c' x) ^ 2)) =
            (∫ x in (0 : ℝ)..L, (u₀ * c' x) * c x) +
            a₁ * (∫ x in (0 : ℝ)..L, (c x) ^ 2) -
            (∫ x in (0 : ℝ)..L, ρ x * c x) +
            (∫ x in (0 : ℝ)..L, (c' x) ^ 2) := by
        rw [intervalIntegral.integral_add
              ((hint_drift.add (hint_c2.const_mul a₁)).sub hint_rhoc) hint_c'2,
            intervalIntegral.integral_sub
              (hint_drift.add (hint_c2.const_mul a₁)) hint_rhoc,
            intervalIntegral.integral_add hint_drift (hint_c2.const_mul a₁),
            intervalIntegral.integral_const_mul]
      rw [hsplit, hdrift_zero] at hftc
      linarith
    -- (3) Drift-independent H¹ a priori bound via Young's inequality
    have hbound :
        (∫ x in (0 : ℝ)..L, (c' x) ^ 2) + (a₁ / 2) * (∫ x in (0 : ℝ)..L, (c x) ^ 2) ≤
          (1 / (2 * a₁)) * (∫ x in (0 : ℝ)..L, (ρ x) ^ 2) := by
      have hyoung :
          (∫ x in (0 : ℝ)..L, ρ x * c x) ≤
            ∫ x in (0 : ℝ)..L, ((a₁ / 2) * (c x) ^ 2 + (1 / (2 * a₁)) * (ρ x) ^ 2) := by
        apply intervalIntegral.integral_mono_on hL hint_rhoc
          ((hint_c2.const_mul (a₁ / 2)).add (hint_rho2.const_mul (1 / (2 * a₁))))
        intro x _
        have hsq : 0 ≤ (a₁ * c x - ρ x) ^ 2 / (2 * a₁) := by positivity
        have hid : (a₁ / 2) * (c x) ^ 2 + (1 / (2 * a₁)) * (ρ x) ^ 2 - ρ x * c x =
            (a₁ * c x - ρ x) ^ 2 / (2 * a₁) := by
          field_simp
          ring
        linarith
      rw [intervalIntegral.integral_add (hint_c2.const_mul (a₁ / 2))
            (hint_rho2.const_mul (1 / (2 * a₁))),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul] at hyoung
      linarith
    -- (4) Uniqueness when ρ = 0
    refine ⟨hdrift_zero, henergy, hbound, ?_⟩
    intro hrho0 x₀ hx₀
    have hrho_int : (∫ x in (0 : ℝ)..L, (ρ x) ^ 2) = 0 := by
      calc (∫ x in (0 : ℝ)..L, (ρ x) ^ 2)
          = ∫ _ in (0 : ℝ)..L, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro x hx
              rw [Set.uIcc_of_le hL] at hx
              dsimp only
              rw [hrho0 x hx]; ring
        _ = 0 := intervalIntegral.integral_zero
    have hc'2_nn : 0 ≤ ∫ x in (0 : ℝ)..L, (c' x) ^ 2 :=
      intervalIntegral.integral_nonneg hL (fun x _ => sq_nonneg (c' x))
    have hc2_nn : 0 ≤ ∫ x in (0 : ℝ)..L, (c x) ^ 2 :=
      intervalIntegral.integral_nonneg hL (fun x _ => sq_nonneg (c x))
    have hc2_zero : (∫ x in (0 : ℝ)..L, (c x) ^ 2) = 0 := by
      rw [hrho_int, mul_zero] at hbound
      nlinarith
    by_contra hne
    rcases eq_or_lt_of_le hL with rfl | hLpos
    · have : x₀ = 0 := le_antisymm hx₀.2 hx₀.1
      subst this
      exact hne hbc0
    · have hpos : 0 < (c x₀) ^ 2 := sq_pos_of_ne_zero hne
      have hcont_c2 : ContinuousOn (fun x => (c x) ^ 2) (Set.Icc (0 : ℝ) L) := hcont_c.pow 2
      rw [Metric.continuousOn_iff] at hcont_c2
      obtain ⟨δ, hδ, hball⟩ := hcont_c2 x₀ hx₀ ((c x₀) ^ 2 / 2) (half_pos hpos)
      set a := max (0 : ℝ) (x₀ - δ / 2)
      set b := min L (x₀ + δ / 2)
      have ha0 : 0 ≤ a := le_max_left _ _
      have hbL : b ≤ L := min_le_left _ _
      have hab : a < b := by
        simp only [a, b, max_lt_iff, lt_min_iff]
        exact ⟨⟨hLpos, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
      have hab_le : a ≤ b := le_of_lt hab
      have hint_0a : IntervalIntegrable (fun x => (c x) ^ 2) volume 0 a :=
        (hcont_c.pow 2).mono (Set.Icc_subset_Icc le_rfl (le_trans hab_le hbL))
          |>.intervalIntegrable_of_Icc (μ := volume) ha0
      have hint_ab : IntervalIntegrable (fun x => (c x) ^ 2) volume a b :=
        (hcont_c.pow 2).mono (Set.Icc_subset_Icc ha0 hbL)
          |>.intervalIntegrable_of_Icc (μ := volume) hab_le
      have hint_bL : IntervalIntegrable (fun x => (c x) ^ 2) volume b L :=
        (hcont_c.pow 2).mono (Set.Icc_subset_Icc (le_trans ha0 hab_le) le_rfl)
          |>.intervalIntegrable_of_Icc (μ := volume) hbL
      have hsplit :
          (∫ x in (0 : ℝ)..L, (c x) ^ 2) =
            (∫ x in (0 : ℝ)..a, (c x) ^ 2) +
            (∫ x in a..b, (c x) ^ 2) +
            (∫ x in b..L, (c x) ^ 2) := by
        rw [intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab,
            intervalIntegral.integral_add_adjacent_intervals (hint_0a.trans hint_ab) hint_bL]
      have h0a_nn : 0 ≤ ∫ x in (0 : ℝ)..a, (c x) ^ 2 :=
        intervalIntegral.integral_nonneg ha0 (fun x _ => sq_nonneg (c x))
      have hbL_nn : 0 ≤ ∫ x in b..L, (c x) ^ 2 :=
        intervalIntegral.integral_nonneg hbL (fun x _ => sq_nonneg (c x))
      have hab_lb : (b - a) * ((c x₀) ^ 2 / 2) ≤ ∫ x in a..b, (c x) ^ 2 := by
        calc (b - a) * ((c x₀) ^ 2 / 2)
            = ∫ _ in a..b, ((c x₀) ^ 2 / 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ x in a..b, (c x) ^ 2 := by
                apply intervalIntegral.integral_mono_on hab_le
                  intervalIntegrable_const hint_ab
                intro y hy
                have hyIcc : y ∈ Set.Icc (0 : ℝ) L :=
                  ⟨le_trans ha0 hy.1, le_trans hy.2 hbL⟩
                have hdist : dist y x₀ < δ := by
                  rw [Real.dist_eq, abs_lt]
                  have ha_ge : x₀ - δ / 2 ≤ a := le_max_right _ _
                  have hb_le : b ≤ x₀ + δ / 2 := min_le_right _ _
                  constructor <;> linarith [hy.1, hy.2]
                have hbd := hball y hyIcc hdist
                rw [Real.dist_eq, abs_lt] at hbd
                linarith
      have hba_pos : 0 < (b - a) * ((c x₀) ^ 2 / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
      linarith
  · -- Part 2: Abstract variational drift-independent H¹ energy estimate
    intro H n₀ n₁ b f a₁ M c ha₁ hskew hf heq
    have hbb : b c c = 0 := hskew c
    have hfc : f c ≤ M * n₀ c := le_trans (le_abs_self (f c)) hf
    have hsq : 0 ≤ (a₁ * n₀ c - M) ^ 2 / (2 * a₁) := by positivity
    have hid : (a₁ / 2) * n₀ c ^ 2 + M ^ 2 / (2 * a₁) - M * n₀ c =
        (a₁ * n₀ c - M) ^ 2 / (2 * a₁) := by
      field_simp
      ring
    linarith
