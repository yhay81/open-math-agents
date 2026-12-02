import OMAStatements.S_mo_468423
import Mathlib

/-!
Proof for mo-468423: `e 1 = 1` and `e 0 = 0`; `e` preserves inverses; for `x ≠ 0`,
`x - y = x (1 - x⁻¹ y)` gives `e (x - y) = e x - e y`. Since `e (-1)` squares to `1`,
it is `±1`; if it were `1 ≠ -1` in `G`, then `-1 = 1` in `F`, and `z = e⁻¹ 2` gives
`z - 1 = 1 - z` in `F` but `e (z - 1) = 1 ≠ -1 = e (1 - z)`. So `e (-y) = -e y`, and
`x + y = x - (-y)` finishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_468423.main := by
  intro F G _ _ e hmul hinv
  have hinj := e.injective
  have h1 : e 1 = 1 := by
    have hm : e 1 * e 1 = e 1 := by rw [← hmul, mul_one]
    have hne : e 1 ≠ 0 := by
      intro h
      have ha : ∀ x, e x = 0 := fun x => by rw [← one_mul x, hmul, h, zero_mul]
      exact one_ne_zero (hinj ((ha 1).trans (ha 0).symm))
    exact mul_left_cancel₀ hne (hm.trans (mul_one _).symm)
  have h0 : e 0 = 0 := by
    have := hinv 1
    rwa [sub_self, h1, sub_self] at this
  have hne0 : ∀ x, x ≠ 0 → e x ≠ 0 := fun x hx h => hx (hinj (h.trans h0.symm))
  have hinvE : ∀ x, x ≠ 0 → e x⁻¹ = (e x)⁻¹ := by
    intro x hx
    have : e x * e x⁻¹ = 1 := by rw [← hmul, mul_inv_cancel₀ hx, h1]
    exact eq_inv_of_mul_eq_one_right this
  have hsub : ∀ x y, x ≠ 0 → e (x - y) = e x - e y := by
    intro x y hx
    have : x - y = x * (1 - x⁻¹ * y) := by rw [mul_sub, mul_one, mul_inv_cancel_left₀ hx]
    rw [this, hmul, hinv, hmul, hinvE x hx, mul_sub, mul_one, mul_inv_cancel_left₀ (hne0 x hx)]
  have hneg1 : e (-1) = -1 := by
    have hc : e (-1) * e (-1) = 1 := by rw [← hmul, neg_one_mul, neg_neg, h1]
    rcases mul_self_eq_one_iff.1 hc with h | h
    · have hF : (-1 : F) = 1 := hinj (h.trans h1.symm)
      rw [h]
      by_contra hG
      have hez : e (e.symm (1 + 1)) = 1 + 1 := e.apply_symm_apply _
      set z := e.symm (1 + 1)
      have hz0 : z ≠ 0 := by
        intro hz0
        rw [hz0, h0] at hez
        exact hG (eq_neg_of_add_eq_zero_left hez.symm)
      have e1 := hsub z 1 hz0
      have e2 := hsub 1 z one_ne_zero
      have hzz : z - 1 = 1 - z := by
        have hnz : -z = z := by rw [← neg_one_mul, hF, one_mul]
        rw [sub_eq_add_neg, sub_eq_add_neg, hnz, hF, add_comm]
      rw [hzz, e2, hez, h1] at e1
      have l : (1 : G) - (1 + 1) = -1 := by abel
      have r : (1 : G) + 1 - 1 = 1 := by abel
      rw [l, r] at e1
      exact hG e1.symm
    · exact h
  have hneg : ∀ y, e (-y) = -e y := by
    intro y; rw [← neg_one_mul, hmul, hneg1, neg_one_mul]
  intro x y
  by_cases hx : x = 0
  · subst hx; rw [zero_add, h0, zero_add]
  · rw [← sub_neg_eq_add x y, hsub _ _ hx, hneg, sub_neg_eq_add]
