import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! Inverse density thresholds for a dyadic progression-free profile.
The bound for two adjacent dyadic intervals uses @mucoucah's reduction R3. -/
namespace Erdos142FirstPassage

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- First index where the integer penalty reaches the specified level. -/
noncomputable def crossing (d : ℕ → ℕ) (h : ∀ m, ∃ j, m ≤ d j) (m : ℕ) : ℕ := by
  classical
  exact Nat.find (h m)

theorem crossing_le_iff (d : ℕ → ℕ) (hm : Monotone d)
    (hh : ∀ m, ∃ j, m ≤ d j) (m j : ℕ) : crossing d hh m ≤ j ↔ m ≤ d j := by
  classical
  constructor
  · intro h
    exact (Nat.find_spec (hh m)).trans (hm h)
  · exact Nat.find_min' (hh m)

/-- A uniform additive error in a penalty is equivalent to a horizontal bracket
on its inverse, with an error in the level instead of in the index. -/
theorem bounded_error_iff_crossings (f g : ℕ → ℕ) (hf : Monotone f) (hg : Monotone g)
    (uf : ∀ m, ∃ j, m ≤ f j) (ug : ∀ m, ∃ j, m ≤ g j) (C : ℕ) :
    (∀ j, f j ≤ g j + C ∧ g j ≤ f j + C) ↔
    (∀ m, crossing g ug m ≤ crossing f uf (m+C) ∧
          crossing f uf m ≤ crossing g ug (m+C)) := by
  constructor
  · intro h m
    constructor
    · apply (crossing_le_iff g hg ug _ _).2
      have a := (crossing_le_iff f hf uf (m+C) (crossing f uf (m+C))).1 le_rfl
      have b := (h (crossing f uf (m+C))).1
      omega
    · apply (crossing_le_iff f hf uf _ _).2
      have a := (crossing_le_iff g hg ug (m+C) (crossing g ug (m+C))).1 le_rfl
      have b := (h (crossing g ug (m+C))).2
      omega
  · intro h j
    constructor
    · by_cases hc : C ≤ f j
      · have a := (h (f j-C)).1
        rw [Nat.sub_add_cancel hc] at a
        have b := (crossing_le_iff f hf uf (f j) j).2 le_rfl
        have c := (crossing_le_iff g hg ug _ j).1 (a.trans b)
        omega
      · omega
    · by_cases hc : C ≤ g j
      · have a := (h (g j-C)).2
        rw [Nat.sub_add_cancel hc] at a
        have b := (crossing_le_iff g hg ug (g j) j).2 le_rfl
        have c := (crossing_le_iff f hf uf _ j).1 (a.trans b)
        omega
      · omega

/-- Once density is at most 2^(-m) on a dyadic scale, the same holds at the next. -/
theorem dyadic_density_step {k m j : ℕ} (hk : 2 ≤ k)
    (h : 2^m * r k (2^j) ≤ 2^j) :
    2^m * r k (2^(j+1)) ≤ 2^(j+1) := by
  have hb : r k (2^(j+1)) ≤ 2*r k (2^j) := by
    rw [pow_succ, Nat.mul_comm]
    exact r_mul_le hk _ _
  calc
    2^m * r k (2^(j+1)) ≤ 2^m * (2*r k (2^j)) := Nat.mul_le_mul_left _ hb
    _ = 2*(2^m * r k (2^j)) := by ring
    _ ≤ 2*(2^j) := Nat.mul_le_mul_left _ h
    _ = 2^(j+1) := by ring

end Erdos142FirstPassage
