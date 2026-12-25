import OMAStatements.S_mo_83004
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_83004.main := by
  intro x y a b e hax hby he
  constructor
  · intro hxy
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hev := he.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < |x - y| / 4))
    filter_upwards [hev] with n hn
    have h1 := hax n
    have h2 := hby n
    have htri : |x - y| ≤ |x - (a n : ℝ)| + |(a n : ℝ) - (b n : ℝ)| + |(b n : ℝ) - y| := by
      have := abs_add_le (x - (a n : ℝ)) ((a n : ℝ) - (b n : ℝ))
      have h' := abs_add_le (x - (b n : ℝ)) ((b n : ℝ) - y)
      rw [show x - (a n : ℝ) + ((a n : ℝ) - (b n : ℝ)) = x - (b n : ℝ) by ring] at this
      rw [show x - (b n : ℝ) + ((b n : ℝ) - y) = x - y by ring] at h'
      linarith
    rw [abs_sub_comm (b n : ℝ) y] at htri
    have hcast : 2 * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by linarith
    exact_mod_cast hcast
  · intro hev hxy
    subst hxy
    obtain ⟨n, hn⟩ := hev.exists
    have h1 := hax n
    have h2 := hby n
    have htri : |(a n : ℝ) - (b n : ℝ)| ≤ |x - (a n : ℝ)| + |x - (b n : ℝ)| := by
      rw [abs_sub_comm x (a n : ℝ)]
      have := abs_add_le ((a n : ℝ) - x) (x - (b n : ℝ))
      rw [show (a n : ℝ) - x + (x - (b n : ℝ)) = (a n : ℝ) - (b n : ℝ) by ring] at this
      exact this
    have hcast : 2 * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by exact_mod_cast hn
    linarith
