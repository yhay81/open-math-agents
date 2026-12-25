import OMAStatements.S_mo_102644
import Mathlib

open OMA.S_mo_102644

theorem OMA.solution : type_of% @OMA.S_mo_102644.main := by
  refine ⟨fun x => by simp [reflectZero], fun x => by simp [reflectOne],
    fun x => by simp [reflectZero, reflectOne]; ring, ?_⟩
  intro x
  let q : ℤ := ⌊x / 2⌋
  let r : ℝ := x - 2 * q
  have hr0 : 0 ≤ r := by
    have := Int.floor_le (x / 2)
    change 0 ≤ x - 2 * (⌊x / 2⌋ : ℝ)
    linarith
  have hr2 : r < 2 := by
    have := Int.lt_floor_add_one (x / 2)
    change x - 2 * (⌊x / 2⌋ : ℝ) < 2
    linarith
  have hex : ∃ y : ℝ, (0 ≤ y ∧ y ≤ 1) ∧ orbit x y := by
    by_cases h1 : r ≤ 1
    · exact ⟨r, ⟨hr0, h1⟩, ⟨q, Or.inl (by change x = x - 2 * q + 2 * q; ring)⟩⟩
    · exact ⟨2 - r, ⟨by linarith, by linarith⟩,
        ⟨q + 1, Or.inr (by push_cast; change x = -(2 - (x - 2 * q)) + 2 * (q + 1); ring)⟩⟩
  rcases hex with ⟨y, hy, horb⟩
  refine ⟨y, ⟨hy, horb⟩, ?_⟩
  rintro z ⟨hz, hzorb⟩
  have htrans : ∃ m : ℤ, z = y + 2 * m ∨ z = -y + 2 * m := by
    rcases horb with ⟨k1, hk1 | hk1⟩ <;> rcases hzorb with ⟨k2, hk2 | hk2⟩
    · exact ⟨k1 - k2, Or.inl (by push_cast; linarith)⟩
    · exact ⟨k2 - k1, Or.inr (by push_cast; linarith)⟩
    · exact ⟨k1 - k2, Or.inr (by push_cast; linarith)⟩
    · exact ⟨k2 - k1, Or.inl (by push_cast; linarith)⟩
  rcases htrans with ⟨m, hm | hm⟩
  · have hm0 : m = 0 := by
      have h1 : (-1 : ℝ) < (m : ℝ) := by linarith
      have h2 : (m : ℝ) < 1 := by linarith
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      omega
    subst hm0; simp at hm; exact hm
  · have hcases : m = 0 ∨ m = 1 := by
      have h1 : (0 : ℝ) ≤ (m : ℝ) := by linarith
      have h2 : (m : ℝ) ≤ 1 := by linarith
      have h1' : (0 : ℤ) ≤ m := by exact_mod_cast h1
      have h2' : m ≤ 1 := by exact_mod_cast h2
      omega
    rcases hcases with rfl | rfl <;> push_cast at hm <;> linarith
