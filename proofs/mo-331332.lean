import OMAStatements.S_mo_331332
import Mathlib.RingTheory.Congruence.Basic

open OMA.S_mo_331332

theorem OMA.solution : type_of% @OMA.S_mo_331332.main := by
  intro R _ p hp hcomm
  have he : (1 - p) * (1 - p) = 1 - p := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]
  have he_comm : ∀ r : R, (1 - p) * r = r * (1 - p) := by
    intro r
    rw [sub_mul, one_mul, mul_sub, mul_one, hcomm r]
  refine ⟨he, he_comm, ?_⟩
  let : Ring (Corner R (1 - p)) := cornerRing (1 - p) he he_comm
  let φ : R →+* Corner R (1 - p) :=
    { toFun := fun r => ⟨(1 - p) * r, by rw [← mul_assoc, he]⟩
      map_one' := Subtype.ext (mul_one (1 - p))
      map_mul' := fun r s => Subtype.ext (by
        change (1 - p) * (r * s) = ((1 - p) * r) * ((1 - p) * s)
        calc (1 - p) * (r * s)
            = ((1 - p) * (1 - p)) * (r * s) := by rw [he]
          _ = (1 - p) * ((1 - p) * r) * s := by rw [mul_assoc, mul_assoc, mul_assoc]
          _ = (1 - p) * (r * (1 - p)) * s := by rw [he_comm r]
          _ = ((1 - p) * r) * ((1 - p) * s) := by rw [mul_assoc, mul_assoc, ← mul_assoc (1 - p) r])
      map_zero' := Subtype.ext (mul_zero (1 - p))
      map_add' := fun r s => Subtype.ext (mul_add (1 - p) r s) }
  have hker : ∀ x y : R, idealCon p hcomm x y ↔ φ x = φ y := by
    intro x y
    constructor
    · rintro ⟨r, hr⟩
      apply Subtype.ext
      change (1 - p) * x = (1 - p) * y
      apply sub_eq_zero.mp
      rw [← mul_sub, hr, ← mul_assoc, sub_mul, one_mul, hp, sub_self, zero_mul]
    · intro hxy
      have hval : (1 - p) * x = (1 - p) * y := congrArg Subtype.val hxy
      refine ⟨x - y, ?_⟩
      have h0 : (1 - p) * (x - y) = 0 := by rw [mul_sub, hval, sub_self]
      rw [sub_mul, one_mul, sub_eq_zero] at h0
      exact h0
  let ψ : (idealCon p hcomm).Quotient →+* Corner R (1 - p) :=
    { toFun := Quotient.lift φ (fun x y h => (hker x y).mp h)
      map_one' := φ.map_one
      map_mul' := fun a b => Quotient.inductionOn₂' a b (fun x y => φ.map_mul x y)
      map_zero' := φ.map_zero
      map_add' := fun a b => Quotient.inductionOn₂' a b (fun x y => φ.map_add x y) }
  have hbij : Function.Bijective ψ := by
    constructor
    · intro a b hab
      refine Quotient.inductionOn₂' a b (fun x y h => ?_) hab
      exact Quotient.sound' ((hker x y).mpr h)
    · rintro ⟨x, hx⟩
      refine ⟨(idealCon p hcomm).mk' x, Subtype.ext ?_⟩
      exact hx
  exact ⟨RingEquiv.ofBijective ψ hbij⟩
