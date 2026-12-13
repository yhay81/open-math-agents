import OMAStatements.S_mo_491461
import Mathlib.Data.Int.GCD

open OMA.S_mo_491461

theorem OMA.solution : type_of% @OMA.S_mo_491461.main := by
  intro A _ m n hcop
  have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n := by
    have h := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one] at h
    exact h
  set a : ℤ := Nat.gcdA m n
  set b : ℤ := Nat.gcdB m n
  constructor
  · rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨hxm, hxn⟩
    change m • x = 0 at hxm
    change n • x = 0 at hxn
    change x = 0
    calc
      x = (1 : ℤ) • x := (one_zsmul x).symm
      _ = ((m : ℤ) * a + (n : ℤ) * b) • x := by rw [hbez]
      _ = ((m : ℤ) * a) • x + ((n : ℤ) * b) • x := add_zsmul x _ _
      _ = a • ((m : ℤ) • x) + b • ((n : ℤ) • x) := by
            rw [mul_comm (m : ℤ) a, mul_comm (n : ℤ) b, mul_zsmul, mul_zsmul]
      _ = a • (m • x) + b • (n • x) := by rw [natCast_zsmul, natCast_zsmul]
      _ = 0 := by rw [hxm, hxn, zsmul_zero, zsmul_zero, add_zero]
  · apply le_antisymm
    · refine sup_le ?_ ?_
      · intro x hx
        change m • x = 0 at hx
        change (m * n) • x = 0
        rw [mul_nsmul, hx, nsmul_zero]
      · intro x hx
        change n • x = 0 at hx
        change (m * n) • x = 0
        rw [mul_comm m n, mul_nsmul, hx, nsmul_zero]
    · intro x hx
      change (m * n) • x = 0 at hx
      have hdecomp : ((n : ℤ) * b) • x + ((m : ℤ) * a) • x = x := by
        rw [← add_zsmul, add_comm, ← hbez, one_zsmul]
      have h1 : ((n : ℤ) * b) • x ∈ torsionSubgroup A m := by
        change m • (((n : ℤ) * b) • x) = 0
        rw [← natCast_zsmul, ← mul_zsmul,
          show (m : ℤ) * ((n : ℤ) * b) = b * ((m * n : ℕ) : ℤ) by
            rw [Int.natCast_mul, ← mul_assoc, mul_comm _ b],
          mul_zsmul, natCast_zsmul, hx, zsmul_zero]
      have h2 : ((m : ℤ) * a) • x ∈ torsionSubgroup A n := by
        change n • (((m : ℤ) * a) • x) = 0
        rw [← natCast_zsmul, ← mul_zsmul,
          show (n : ℤ) * ((m : ℤ) * a) = a * ((m * n : ℕ) : ℤ) by
            rw [Int.natCast_mul, ← mul_assoc, mul_comm (n : ℤ) (m : ℤ), mul_comm _ a],
          mul_zsmul, natCast_zsmul, hx, zsmul_zero]
      rw [← hdecomp]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left h1) (AddSubgroup.mem_sup_right h2)
