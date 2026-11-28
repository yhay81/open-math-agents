import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

namespace TerminalFive

/-- The five symmetric quadratic samples give a quarter-point inequality. -/
theorem quarter_of_fourth (u v w ε : ℝ)
    (h : -ε ≤ w - 4*v + 6*u - 4*v + w) :
    v ≤ (3*u + w)/4 + ε/8 := by linarith

/-- Both starts of the alternating sample compare values a quarter-period apart. -/
theorem alternating_of_fourth (u v ε : ℝ)
    (h : -ε ≤ u - 4*v + 6*u - 4*v + u)
    (h' : -ε ≤ v - 4*u + 6*v - 4*u + v) :
    |u-v| ≤ ε/8 := by
  rw [abs_le]
  constructor <;> linarith

/-- After subtracting an affine chord, an approximate quarter-point inequality
controls the maximum excess on its complete compact interval. -/
theorem quarter_chord_excess (g : ℝ → ℝ) (ε : ℝ)
    (hc : ContinuousOn g (Set.Icc 0 1))
    (hzero : g 0 = 0) (hone : g 1 = 0)
    (hq : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      g ((3*x+y)/4) ≤ (3*g x+g y)/4 + ε/8) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, g t ≤ ε/2 := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num)) hc
  have h0 : (0:ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1:ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hm0 := hm.1
  have hm1 := hm.2
  have hbound : g m ≤ ε/2 := by
    by_cases small : m ≤ 3/4
    · have hy : 4*m/3 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have h := hq _ hy 0 h0
      rw [show (3*(4*m/3)+0)/4 = m by ring, hzero] at h
      have hd : g (4*m/3) ≤ g m := hmax hy
      linarith only [h, hd]
    · have hy : (4*m-1)/3 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have h := hq _ hy 1 h1
      rw [show (3*((4*m-1)/3)+1)/4 = m by ring, hone] at h
      have hd : g ((4*m-1)/3) ≤ g m := hmax hy
      linarith only [h, hd]
  intro t ht
  exact (hmax ht).trans hbound

end TerminalFive
