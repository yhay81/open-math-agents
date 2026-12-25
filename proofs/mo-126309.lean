import OMAStatements.S_mo_126309
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126309.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ x d hd hkos
    have hodd : Odd (d * d) := hd.mul hd
    rw [hodd.neg_one_pow, neg_one_zsmul] at hkos
    have h2 : (2 : ℕ) • (x * x) = 0 := by
      rw [two_nsmul]
      calc x * x + x * x
          = x * x + (-(x * x)) := by conv_lhs => rhs; rw [hkos]
        _ = 0 := add_neg_cancel _
    exact ⟨h2, fun hreg ↦ hreg _ h2⟩
  · intro k
    have h1 : (-1 : ZMod 2) = 1 := by decide
    rw [h1, one_pow]
  · intro n hn r hr
    have hcop : Nat.Coprime 2 n := hn.coprime_two_left
    have hu : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop
    exact (hu.mul_right_eq_zero).mp hr
