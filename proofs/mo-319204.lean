import OMAStatements.S_mo_319204
import Mathlib

namespace OMA.P_mo_319204

open OMA.S_mo_319204

end OMA.P_mo_319204

open OMA.P_mo_319204 OMA.S_mo_319204 in
theorem OMA.solution : type_of% @OMA.S_mo_319204.main := by
  intro u g
  refine ⟨?_, ⟨by decide, by revert g; decide⟩, ?_, ?_, ?_, by decide, by decide⟩
  · fin_cases u <;> dsimp only
    · constructor
      · intro h
        have h0 : addOrderOf (0 : ZMod 8) = 1 := addOrderOf_zero
        change addOrderOf (0 : ZMod 8) = 8 at h; omega
      · intro h
        change (0 : ZMod 8) = 1 ∨ (0 : ZMod 8) = 3 ∨ (0 : ZMod 8) = 5 ∨ (0 : ZMod 8) = 7 at h
        rcases h with h | h | h | h <;> exact absurd h (by decide)
    · refine ⟨fun _ => Or.inl rfl, fun _ => ?_⟩
      change addOrderOf (1 : ZMod 8) = 8; rw [ZMod.addOrderOf_one]
    · constructor
      · intro h
        change addOrderOf (2 : ZMod 8) = 8 at h
        have h4 : 4 • (2 : ZMod 8) = 0 := by decide
        have hd := addOrderOf_dvd_of_nsmul_eq_zero h4
        have hle := Nat.le_of_dvd (by norm_num) hd
        omega
      · intro h
        change (2 : ZMod 8) = 1 ∨ (2 : ZMod 8) = 3 ∨ (2 : ZMod 8) = 5 ∨ (2 : ZMod 8) = 7 at h
        rcases h with h | h | h | h <;> exact absurd h (by decide)
    · refine ⟨fun _ => Or.inr (Or.inl rfl), fun _ => ?_⟩
      change addOrderOf (3 : ZMod 8) = 8
      have h8 : 8 • (3 : ZMod 8) = 0 := by decide
      have h4 : 4 • (3 : ZMod 8) ≠ 0 := by decide
      have hd := addOrderOf_dvd_of_nsmul_eq_zero h8
      have hnd : ¬ addOrderOf (3 : ZMod 8) ∣ 4 := fun h => h4 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
      have hpos : 0 < addOrderOf (3 : ZMod 8) := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hd; omega
      have hle := Nat.le_of_dvd (by norm_num) hd
      interval_cases h : addOrderOf (3 : ZMod 8) <;> simp_all
    · constructor
      · intro h
        change addOrderOf (4 : ZMod 8) = 8 at h
        have h2 : 2 • (4 : ZMod 8) = 0 := by decide
        have hd := addOrderOf_dvd_of_nsmul_eq_zero h2
        have hle := Nat.le_of_dvd (by norm_num) hd
        omega
      · intro h
        change (4 : ZMod 8) = 1 ∨ (4 : ZMod 8) = 3 ∨ (4 : ZMod 8) = 5 ∨ (4 : ZMod 8) = 7 at h
        rcases h with h | h | h | h <;> exact absurd h (by decide)
    · refine ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => ?_⟩
      change addOrderOf (5 : ZMod 8) = 8
      have h8 : 8 • (5 : ZMod 8) = 0 := by decide
      have h4 : 4 • (5 : ZMod 8) ≠ 0 := by decide
      have hd := addOrderOf_dvd_of_nsmul_eq_zero h8
      have hnd : ¬ addOrderOf (5 : ZMod 8) ∣ 4 := fun h => h4 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
      have hpos : 0 < addOrderOf (5 : ZMod 8) := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hd; omega
      have hle := Nat.le_of_dvd (by norm_num) hd
      interval_cases h : addOrderOf (5 : ZMod 8) <;> simp_all
    · constructor
      · intro h
        change addOrderOf (6 : ZMod 8) = 8 at h
        have h4 : 4 • (6 : ZMod 8) = 0 := by decide
        have hd := addOrderOf_dvd_of_nsmul_eq_zero h4
        have hle := Nat.le_of_dvd (by norm_num) hd
        omega
      · intro h
        change (6 : ZMod 8) = 1 ∨ (6 : ZMod 8) = 3 ∨ (6 : ZMod 8) = 5 ∨ (6 : ZMod 8) = 7 at h
        rcases h with h | h | h | h <;> exact absurd h (by decide)
    · refine ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ => ?_⟩
      change addOrderOf (7 : ZMod 8) = 8
      have h8 : 8 • (7 : ZMod 8) = 0 := by decide
      have h4 : 4 • (7 : ZMod 8) ≠ 0 := by decide
      have hd := addOrderOf_dvd_of_nsmul_eq_zero h8
      have hnd : ¬ addOrderOf (7 : ZMod 8) ∣ 4 := fun h => h4 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
      have hpos : 0 < addOrderOf (7 : ZMod 8) := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hd; omega
      have hle := Nat.le_of_dvd (by norm_num) hd
      interval_cases h : addOrderOf (7 : ZMod 8) <;> simp_all
  · let toK : (ZMod 8)ˣ → Multiplicative (ZMod 2 × ZMod 2) := fun x =>
      if x.val = 1 then Multiplicative.ofAdd (0, 0)
      else if x.val = 3 then Multiplicative.ofAdd (1, 0)
      else if x.val = 5 then Multiplicative.ofAdd (0, 1)
      else Multiplicative.ofAdd (1, 1)
    let fromK : Multiplicative (ZMod 2 × ZMod 2) → (ZMod 8)ˣ := fun y =>
      let p := Multiplicative.toAdd y
      if p = (0, 0) then 1
      else if p = (1, 0) then ⟨3, 3, by decide, by decide⟩
      else if p = (0, 1) then ⟨5, 5, by decide, by decide⟩
      else ⟨7, 7, by decide, by decide⟩
    refine ⟨{
      toFun := toK
      invFun := fromK
      left_inv := by decide
      right_inv := by decide
      map_mul' := by decide }⟩
  · intro hodd
    rcases hodd with rfl | rfl | rfl | rfl <;> decide
  · have hcard : Nat.card indetSub = 2 := by
      let u5 : (ZMod 8)ˣ := ⟨5, 5, by decide, by decide⟩
      have heq : indetSub ≃ Bool :=
        { toFun := fun x => decide (x.1.val = 1)
          invFun := fun b => if b then ⟨1, Or.inl rfl⟩ else ⟨u5, Or.inr rfl⟩
          left_inv := fun ⟨x, hx⟩ => by
            rcases hx with h1 | h5
            · have hxeq : x = 1 := Units.ext h1
              subst hxeq
              apply Subtype.ext; simp
            · have hxeq : x = u5 := Units.ext h5
              subst hxeq
              apply Subtype.ext
              have hne : (5 : ZMod 8) ≠ 1 := by decide
              dsimp only [u5]
              rw [if_neg (by simpa [decide_eq_true_eq] using hne)]
          right_inv := fun b => by cases b <;> decide }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]
    refine ⟨hcard, ?_⟩
    have hmul := Subgroup.card_mul_index indetSub
    rw [hcard, show Nat.card (ZMod 8)ˣ = 4 from by rw [Nat.card_eq_fintype_card]; decide] at hmul
    omega
