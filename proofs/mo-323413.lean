import OMAStatements.S_mo_323413
import Mathlib.Data.ZMod.Basic

theorem OMA.solution : type_of% @OMA.S_mo_323413.main := by
  intro n m hn hm
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  let f : ℤ →+ ZMod (n * m) :=
    { toFun := fun k => (m : ZMod (n * m)) * (k : ZMod (n * m))
      map_zero' := by simp
      map_add' := fun a b => by simp [mul_add] }
  have hf : f n = 0 := by
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_natCast, ← Nat.cast_mul,
      mul_comm, ZMod.natCast_self]
  let ι : ZMod n →+ ZMod (n * m) := ZMod.lift n ⟨f, hf⟩
  have hι : ∀ k : ℕ, ι (k : ZMod n) = ((m * k : ℕ) : ZMod (n * m)) := by
    intro k
    have h1 : (k : ZMod n) = ((k : ℤ) : ZMod n) := by simp
    rw [h1, ZMod.lift_coe]
    show (m : ZMod (n * m)) * ((k : ℤ) : ZMod (n * m)) = ((m * k : ℕ) : ZMod (n * m))
    simp [Nat.cast_mul]
  refine ⟨ι, hι, ?_, ?_, ?_⟩
  · intro x y hxy
    have hsub : ι (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [← ZMod.natCast_zmod_val (x - y), hι] at hsub
    have hdvd : n * m ∣ m * (x - y).val := (ZMod.natCast_eq_zero_iff _ _).mp hsub
    rw [mul_comm n m] at hdvd
    have hdvd' : n ∣ (x - y).val := (Nat.mul_dvd_mul_iff_left hm).mp hdvd
    have hval : (x - y).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (ZMod.val_lt (x - y))
    have hzero : x - y = 0 := by rw [← ZMod.natCast_zmod_val (x - y), hval, Nat.cast_zero]
    exact sub_eq_zero.mp hzero
  · intro y
    refine ⟨(y.val : ZMod (n * m)), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  · ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl⟩
      rw [← ZMod.natCast_zmod_val z, hι, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    · intro hx
      rw [← ZMod.natCast_zmod_val x, map_natCast] at hx
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hx
      refine ⟨(k : ZMod n), ?_⟩
      rw [hι, ← hk, ZMod.natCast_zmod_val]
