import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RankinEvenFive

/-- A step of size at most one third cannot wrap between two representatives
in the half-open interval [0, 2/3). -/
theorem shortStep {x y v : ℝ} (n : ℤ) (hx : 0 ≤ x ∧ x < 2/3)
    (hy : 0 ≤ y ∧ y < 2/3) (hv : -(1/3 : ℝ) ≤ v ∧ v ≤ 1/3)
    (h : y = x + v + n) : y = x + v := by
  by_cases hn : n = 0
  · simpa [hn] using h
  · rcases lt_or_gt_of_ne hn with hneg | hpos
    · have hi : n ≤ -1 := by omega
      have hreal : (n : ℝ) ≤ -1 := by exact_mod_cast hi
      linarith [hx.2, hy.1, hv.2]
    · have hi : 1 ≤ n := by omega
      have hreal : 1 ≤ (n : ℝ) := by exact_mod_cast hi
      linarith [hx.1, hy.2, hv.1]

/-- The even three terms of an arbitrary five-term circle progression that
lies in [0, 2/3) already form an ordinary real arithmetic progression. -/
theorem evenFive (a θ : ℝ) (x : Fin 5 → ℝ) (n : Fin 5 → ℤ)
    (hθ : -(1/2 : ℝ) ≤ θ ∧ θ ≤ 1/2)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2/3)
    (h : ∀ i : Fin 5, x i = a + (i.val : ℝ) * θ + n i) :
    x 0 + x 4 = 2 * x 2 := by
  have step (i j : Fin 5) (v : ℝ) (t : ℤ)
      (hv : -(1/3 : ℝ) ≤ v ∧ v ≤ 1/3)
      (heq : ((j.val : ℝ) - (i.val : ℝ)) * θ = v + t) : x j = x i + v := by
    apply shortStep (t + n j - n i) (hx i) (hx j) hv
    push_cast
    linear_combination h j - h i + heq
  by_cases hs : -(1/3 : ℝ) ≤ θ ∧ θ ≤ 1/3
  · have h₀ := step 0 1 θ 0 hs (by norm_num)
    have h₁ := step 1 2 θ 0 hs (by norm_num)
    have h₂ := step 2 3 θ 0 hs (by rw [show (3 : Fin 5).val = 3 by decide]; norm_num)
    have h₃ := step 3 4 θ 0 hs (by rw [show (3 : Fin 5).val = 3 by decide, show (4 : Fin 5).val = 4 by decide]; norm_num)
    linarith
  · obtain ⟨v, t, hv, heq⟩ : ∃ (v : ℝ) (t : ℤ),
        (-(1/3 : ℝ) ≤ v ∧ v ≤ 1/3) ∧ 2 * θ = v + t := by
      by_cases hneg : θ < -(1/3 : ℝ)
      · refine ⟨2 * θ + 1, -1, ⟨?_, ?_⟩, ?_⟩ <;> norm_num <;> linarith [hθ.1]
      · have hpos : 1/3 < θ := by
          by_contra! hle
          exact hs ⟨le_of_not_gt hneg, hle⟩
        refine ⟨2 * θ - 1, 1, ⟨?_, ?_⟩, ?_⟩ <;> norm_num <;> linarith [hθ.2]
    have h₀ := step 0 2 v t hv (by norm_num; exact heq)
    have h₂ := step 2 4 v t hv (by change ((4 : ℝ)-2)*θ = v + t; norm_num; exact heq)
    linarith

/-- Distance to the left half of the circle chart. -/
noncomputable def hinge (x : ℝ) : ℝ := max (x - 1/2) 0

theorem hingeMidpointNonneg (x y z : ℝ) (h : x+z = 2*y) :
    0 ≤ hinge x + hinge z - 2 * hinge y := by
  unfold hinge
  by_cases hy : y - 1/2 ≤ 0
  · rw [max_eq_right hy]
    linarith [le_max_right (x-1/2) 0, le_max_right (z-1/2) 0]
  · rw [max_eq_left (le_of_not_ge hy)]
    linarith [le_max_left (x-1/2) 0, le_max_left (z-1/2) 0]

/-- A trimmed chord with a small hinge deficit stays on one side. -/
theorem hingeSameSide (x y z ε : ℝ) (hε : 0 < ε) (h : x+z = 2*y)
    (hx : x ≤ 1/2 - ε ∨ 1/2 + ε ≤ x)
    (hz : z ≤ 1/2 - ε ∨ 1/2 + ε ≤ z)
    (hd : hinge x + hinge z - 2 * hinge y < ε) :
    (x < 1/2 ∧ z < 1/2) ∨ (1/2 < x ∧ 1/2 < z) := by
  rcases hx with hx | hx <;> rcases hz with hz | hz
  · left; constructor <;> linarith
  · exfalso
    unfold hinge at hd
    rw [max_eq_right (by linarith : x - 1/2 ≤ 0),
      max_eq_left (by linarith : 0 ≤ z - 1/2)] at hd
    by_cases hy : y - 1/2 ≤ 0
    · rw [max_eq_right hy] at hd; linarith
    · rw [max_eq_left (le_of_not_ge hy)] at hd; linarith
  · exfalso
    unfold hinge at hd
    rw [max_eq_left (by linarith : 0 ≤ x - 1/2),
      max_eq_right (by linarith : z - 1/2 ≤ 0)] at hd
    by_cases hy : y - 1/2 ≤ 0
    · rw [max_eq_right hy] at hd; linarith
    · rw [max_eq_left (le_of_not_ge hy)] at hd; linarith
  · right; constructor <;> linarith

/-- The ordinary five positions in a chord whose ends are on one side of the
fold have the same integer part after doubling their real representatives. -/
theorem unitEnvelope (x z v : ℝ) (hx : 0 ≤ x ∧ x < 2/3) (hz : 0 ≤ z ∧ z < 2/3)
    (hv : 2*z = 2*x + 4*v) (hs : (x < 1/2 ∧ z < 1/2) ∨ (1/2 < x ∧ 1/2 < z)) :
    ∃ q : ℤ, ∀ i : Fin 5, (q : ℝ) ≤ 2*x + (i.val : ℝ)*v ∧
      2*x + (i.val : ℝ)*v < (q : ℝ) + 1 := by
  rcases hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · refine ⟨0, fun i => ?_⟩
    fin_cases i <;> norm_num <;> constructor <;> linarith [hx.1, hz.1]
  · refine ⟨1, fun i => ?_⟩
    fin_cases i <;> norm_num <;> constructor <;> linarith [hx.2, hz.2]

/-- Folding all five torus points gives an ordinary affine sequence once the
real even endpoints have stayed on the same side of the cut. -/
theorem foldedFive (a θ : ℝ) (x : Fin 5 → ℝ) (n : Fin 5 → ℤ)
    (hθ : -(1/2 : ℝ) ≤ θ ∧ θ ≤ 1/2)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2/3)
    (h : ∀ i : Fin 5, x i = a + (i.val : ℝ) * θ + n i)
    (hs : (x 0 < 1/2 ∧ x 4 < 1/2) ∨ (1/2 < x 0 ∧ 1/2 < x 4)) :
    ∃ b : ℝ, ∀ i : Fin 5,
      Int.fract (2 * x i) = b + (i.val : ℝ) * (x 2 - x 0) := by
  have heven := evenFive a θ x n hθ hx h
  obtain ⟨q, hq⟩ := unitEnvelope (x 0) (x 4) (x 2 - x 0) (hx 0) (hx 4) (by linarith) hs
  refine ⟨2 * x 0 - q, fun i => ?_⟩
  have hcong : Int.fract (2 * x i) = Int.fract (2*x 0 + (i.val : ℝ) * (x 2 - x 0)) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨2 * n i - 2 * n 0 - (i.val : ℤ) * (n 2 - n 0), ?_⟩
    rw [h i, h 0, h 2]
    push_cast
    norm_num
    ring
  rw [hcong, Int.fract, Int.floor_eq_iff.mpr (hq i)]
  ring

end RankinEvenFive
