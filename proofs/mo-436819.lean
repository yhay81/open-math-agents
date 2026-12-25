import OMAStatements.S_mo_436819
import Mathlib

namespace OMA.P_mo_436819

open OMA.S_mo_436819

end OMA.P_mo_436819

open OMA.P_mo_436819 OMA.S_mo_436819 in
theorem OMA.solution : type_of% @OMA.S_mo_436819.main := by
  intro s t r p k j A _ x y
  refine ⟨by ring, ?_, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · unfold etaStem; push_cast; ring
  · unfold betaStem; push_cast; ring
  · unfold betaStem
    exact ⟨((p : ℤ) ^ 2 - 1) * (k : ℤ) - ((p : ℤ) - 1) - 1, by ring⟩
  · intro h2 h4
    have hd : addOrderOf x ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero h4
    have hnd : ¬ addOrderOf x ∣ 2 := fun h => h2 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
    have hpos : 0 < addOrderOf x := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hd; omega
    have hle : addOrderOf x ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    interval_cases h : addOrderOf x <;> simp_all
  · intro hx hy
    have h2x : 2 • x ≠ 0 := by
      intro h0
      have := addOrderOf_dvd_of_nsmul_eq_zero h0
      rw [hx] at this; norm_num at this
    have h4x : 4 • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
    have h2 : 2 • (x + y) ≠ 0 := by
      rw [nsmul_add, hy, add_zero]; exact h2x
    have h4 : 4 • (x + y) = 0 := by
      rw [nsmul_add, h4x, zero_add, show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul, hy, nsmul_zero]
    have hd : addOrderOf (x + y) ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero h4
    have hnd : ¬ addOrderOf (x + y) ∣ 2 := fun h => h2 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
    have hpos : 0 < addOrderOf (x + y) := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hd; omega
    have hle : addOrderOf (x + y) ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    interval_cases h : addOrderOf (x + y) <;> simp_all
  · refine ⟨?_, ?_, by decide⟩
    · have h4 : 4 • (1 : ZMod 4) = 0 := by decide
      have h2 : 2 • (1 : ZMod 4) ≠ 0 := by decide
      have hd := addOrderOf_dvd_of_nsmul_eq_zero h4
      have hnd : ¬ addOrderOf (1 : ZMod 4) ∣ 2 := fun h => h2 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
      have hpos : 0 < addOrderOf (1 : ZMod 4) := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hd; omega
      have hle := Nat.le_of_dvd (by norm_num) hd
      interval_cases h : addOrderOf (1 : ZMod 4) <;> simp_all
    · have h2 : 2 • (2 : ZMod 4) = 0 := by decide
      have h1 : 1 • (2 : ZMod 4) ≠ 0 := by decide
      have hd := addOrderOf_dvd_of_nsmul_eq_zero h2
      have hnd : ¬ addOrderOf (2 : ZMod 4) ∣ 1 := fun h => h1 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
      have hpos : 0 < addOrderOf (2 : ZMod 4) := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hd; omega
      have hle := Nat.le_of_dvd (by norm_num) hd
      interval_cases h : addOrderOf (2 : ZMod 4) <;> simp_all
