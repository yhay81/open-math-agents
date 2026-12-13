import OMAStatements.S_mo_106862
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_106862 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106862.main) := by
  intro hclaim
  -- S = {(x, y) | x - 2 ≥ 0, y ≥ 0, 1 - x^2 * y ≥ 0}
  let p₁ : List (ℤ × ℕ × ℕ) := [(1, 1, 0), (-2, 0, 0)]
  let p₂ : List (ℤ × ℕ × ℕ) := [(1, 0, 1)]
  let p₃ : List (ℤ × ℕ × ℕ) := [(1, 0, 0), (-1, 2, 1)]
  let P : List (List (ℤ × ℕ × ℕ)) := [p₁, p₂, p₃]
  have hmem : ∀ z : ℝ × ℝ, z ∈ semialgSet P ↔
      2 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 ^ 2 * z.2 ≤ 1 := by
    intro ⟨x, y⟩
    simp only [semialgSet, Set.mem_ofPred_eq, P, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, evalPoly2, p₁, p₂, p₃, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
      pow_zero, pow_one, one_mul, mul_one, add_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by linarith, by linarith, by linarith⟩
  -- 1. Finite volume: S ⊆ ⋃ n : ℕ, [n+2, n+3] × [0, 1/(n+2)^2]
  have hsub : semialgSet P ⊆
      ⋃ n : ℕ, Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3) ×ˢ
        Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 2) ^ 2) := by
    intro ⟨x, y⟩ hxy
    rcases (hmem (x, y)).mp hxy with ⟨hx, hy, hxy1⟩
    refine Set.mem_iUnion.mpr ⟨Nat.floor (x - 2), ?_⟩
    have hfl_le : (Nat.floor (x - 2) : ℝ) ≤ x - 2 := Nat.floor_le (by linarith)
    have hlt_fl : x - 2 < (Nat.floor (x - 2) : ℝ) + 1 := Nat.lt_floor_add_one (x - 2)
    have hn_pos : (0 : ℝ) < (Nat.floor (x - 2) : ℝ) + 2 := by positivity
    refine ⟨⟨by linarith, by linarith⟩, ⟨hy, ?_⟩⟩
    rw [le_div_iff₀ (by positivity)]
    have hsq : ((Nat.floor (x - 2) : ℝ) + 2) ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith
  have hfin : volume (semialgSet P) < ⊤ := by
    have hle1 : volume (semialgSet P) ≤
        ∑' n : ℕ, volume (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3) ×ˢ
          Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 2) ^ 2)) :=
      (measure_mono hsub).trans (measure_iUnion_le _)
    have hterm : ∀ n : ℕ,
        volume (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3) ×ˢ
          Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 2) ^ 2)) =
        ENNReal.ofReal (1 / ((n : ℝ) + 2) ^ 2) := by
      intro n
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      have h1 : ((n : ℝ) + 3) - ((n : ℝ) + 2) = 1 := by ring
      have h2 : 1 / ((n : ℝ) + 2) ^ 2 - 0 = 1 / ((n : ℝ) + 2) ^ 2 := by ring
      rw [h1, h2, ENNReal.ofReal_one, one_mul]
    simp_rw [hterm] at hle1
    have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) := by
      have hp : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
        simp [Real.summable_nat_rpow_inv]
      have hshift : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
        hp.comp_injective (fun a b h => by omega)
      refine hshift.congr (fun n => ?_)
      push_cast
      rw [one_div]
    have hlt : (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 2) ^ 2)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hle1 hlt
  -- 2. Positive volume: [2, 3] × [0, 1/9] ⊆ S
  have hrect : Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) (1 / 9) ⊆ semialgSet P := by
    intro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rw [hmem]
    refine ⟨hx1, hy1, ?_⟩
    have hsq : x ^ 2 ≤ 9 := by nlinarith
    nlinarith
  have hpos : 0 < volume (semialgSet P) := by
    have hvol : volume (Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) (1 / 9)) = ENNReal.ofReal (1 / 9) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      norm_num
    have h1 : 0 < ENNReal.ofReal (1 / 9 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
    rw [← hvol] at h1
    exact lt_of_lt_of_le h1 (measure_mono hrect)
  -- 3. At k = 1, truncatedGridCover (semialgSet P) 1 = ∅ since every cube has x ≤ 1 < 2
  have hempty : truncatedGridCover (semialgSet P) 1 = ∅ := by
    ext ⟨x, y⟩
    simp only [truncatedGridCover, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
    intro i hi j _ hne _
    rcases hne with ⟨⟨x0, y0⟩, hx0S, hx0C⟩
    have hx0_ge : 2 ≤ x0 := ((hmem (x0, y0)).mp hx0S).1
    have hi_lt : i < 1 := by
      have := (Finset.mem_Ico.mp hi).2
      norm_num at this
      exact this
    have hi_le : i + 1 ≤ 1 := by omega
    have hx0_le : x0 ≤ ((i + 1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := hx0C.1.2
    have hi_le_r : ((i + 1 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hi_le
    simp only [Nat.cast_one, div_one] at hx0_le
    linarith
  -- 4. Contradiction from hclaim P hfin 1 le_rfl
  have hle := hclaim P hfin 1 le_rfl
  rw [hempty, measure_empty] at hle
  exact not_lt_of_ge hle hpos
