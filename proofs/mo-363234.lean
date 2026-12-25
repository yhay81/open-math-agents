import OMAStatements.S_mo_363234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363234.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d ν _hd hdn hν
    unfold OMA.S_mo_363234.h0Hypersurface OMA.S_mo_363234.binomZ
    dsimp only
    have hm : (ν : ℤ) * ((d : ℤ) - (n : ℤ) - 1) < 0 :=
      mul_neg_of_pos_of_neg (by omega) (by omega)
    rw [if_pos (by omega), if_pos (by omega)]
  · intro n ν
    unfold OMA.S_mo_363234.h0Hypersurface OMA.S_mo_363234.binomZ
    dsimp only
    have hm : (ν : ℤ) * ((n + 1 : ℕ) - (n : ℤ) - 1) = 0 := by push_cast; ring
    rw [hm, add_zero, if_neg (by omega), if_pos (by omega)]
    simp
  · intro n d ν hn hd hν
    unfold OMA.S_mo_363234.h0Hypersurface OMA.S_mo_363234.binomZ
    dsimp only
    have hm_pos : 1 ≤ (ν : ℤ) * ((d : ℤ) - (n : ℤ) - 1) := by
      have h1 : (1 : ℤ) ≤ (ν : ℤ) := by exact_mod_cast hν
      have h2 : (1 : ℤ) ≤ (d : ℤ) - (n : ℤ) - 1 := by omega
      nlinarith
    have hge1 : ¬ ((n : ℤ) + (ν : ℤ) * ((d : ℤ) - (n : ℤ) - 1) < (n : ℤ)) := by omega
    rw [if_neg hge1]
    set A := ((n : ℤ) + (ν : ℤ) * ((d : ℤ) - (n : ℤ) - 1)).toNat
    have hAn : n < A := by omega
    by_cases h2 : (n : ℤ) + (ν : ℤ) * ((d : ℤ) - (n : ℤ) - 1) - (d : ℤ) < (n : ℤ)
    · rw [if_pos h2, Nat.sub_zero]
      exact Nat.choose_pos hAn.le
    · rw [if_neg h2]
      set B := ((n : ℤ) + (ν : ℤ) * ((d : ℤ) - (n : ℤ) - 1) - (d : ℤ)).toNat
      have hBA : B < A := by omega
      have hBn : n ≤ B := by omega
      have hlt : Nat.choose B n < Nat.choose A n := by
        have hstep : ∀ k : ℕ, n ≤ k → Nat.choose k n ≤ Nat.choose (k + 1) n := fun k _ ↦
          Nat.choose_le_succ k n
        have hstrict : Nat.choose B n < Nat.choose (B + 1) n := by
          cases n with
          | zero => omega
          | succ n' =>
            rw [Nat.choose_succ_succ]
            have hpos : 0 < Nat.choose B n' := Nat.choose_pos (Nat.le_of_succ_le hBn)
            exact Nat.lt_add_of_pos_left hpos
        have hmono : ∀ j : ℕ, Nat.choose (B + 1) n ≤ Nat.choose (B + 1 + j) n := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            exact ih.trans (by
              rw [show B + 1 + (j + 1) = (B + 1 + j) + 1 by omega]
              exact hstep (B + 1 + j) (by omega))
        calc Nat.choose B n < Nat.choose (B + 1) n := hstrict
          _ ≤ Nat.choose (B + 1 + (A - (B + 1))) n := hmono (A - (B + 1))
          _ = Nat.choose A n := by rw [show B + 1 + (A - (B + 1)) = A by omega]
      omega
  · decide
