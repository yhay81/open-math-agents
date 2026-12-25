import OMAStatements.S_mo_278236
import Mathlib

open OMA.S_mo_278236

theorem OMA.solution : type_of% @OMA.S_mo_278236.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ Δ h1 a b c
    refine ⟨?_, ?_, ?_⟩
    · unfold bvBracket; rw [mul_comm a b]; ring
    · unfold bvBracket; rw [mul_one, h1]; ring
    · simp only [bvBracket, mul_add, map_add]; ring
  · intro A _ Δ h7 a b c
    have h := h7 a b c
    unfold bvBracket
    rw [show a * (b * c) = a * b * c by ring]
    linear_combination h
  · intro A _ Δ hsq a b
    unfold bvBracket
    simp only [map_sub, hsq, zero_mul, mul_zero]
    ring
  · intro n h
    refine ⟨?_, ?_⟩
    · funext p q
      unfold hMirror
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · unfold hodgeChi hMirror
      rw [Finset.mul_sum]
      let rev : Fin (n + 1) ≃ Fin (n + 1) :=
        { toFun := fun p => ⟨n - p.1, by omega⟩
          invFun := fun p => ⟨n - p.1, by omega⟩
          left_inv := fun p => Fin.ext (by dsimp only; omega)
          right_inv := fun p => Fin.ext (by dsimp only; omega) }
      calc ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), (-1 : ℤ) ^ (p.1 + q.1) * h (rev p) q
          = ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), (-1 : ℤ) ^ ((rev p).1 + q.1) * h p q := by
            rw [← Equiv.sum_comp rev (fun p => ∑ q : Fin (n + 1), (-1 : ℤ) ^ (p.1 + q.1) * h (rev p) q)]
            apply Finset.sum_congr rfl; intro p _
            apply Finset.sum_congr rfl; intro q _
            rw [show rev (rev p) = p from rev.left_inv p]
        _ = ∑ p : Fin (n + 1), (-1 : ℤ) ^ n * ∑ q : Fin (n + 1), (-1 : ℤ) ^ (p.1 + q.1) * h p q := by
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q _
            rw [← mul_assoc]
            congr 1
            rw [← pow_add]
            have hp : p.1 ≤ n := Nat.le_of_lt_succ p.2
            have hr : (rev p).1 = n - p.1 := rfl
            have hpow : (-1 : ℤ) ^ ((rev p).1 + q.1) * (-1 : ℤ) ^ (2 * p.1) =
                (-1 : ℤ) ^ (n + (p.1 + q.1)) := by
              rw [← pow_add, hr, show (n - p.1) + q.1 + 2 * p.1 = n + (p.1 + q.1) by omega]
            have heven : (-1 : ℤ) ^ (2 * p.1) = 1 := by
              rw [pow_mul]; norm_num
            rw [heven, mul_one] at hpow
            exact hpow
