import OMAStatements.S_mo_401958
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Nat.Choose.Sum

theorem OMA.solution : type_of% @OMA.S_mo_401958.main := by
  intro A _ hul
  have hnat : ∀ (k : ℕ) (a : A), ‖a * (k : A)‖ ≤ ‖a‖ := by
    intro k a
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, mul_add, mul_one]
      exact (hul _ _).trans (max_le ih (le_refl _))
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → A) (M : ℝ),
      0 ≤ M → (∀ k ∈ s, ‖f k‖ ≤ M) → ‖∑ k ∈ s, f k‖ ≤ M := by
    intro s f M hM
    induction s using Finset.induction_on with
    | empty => intro _; simp [hM]
    | insert a t ha ih =>
      intro hf
      rw [Finset.sum_insert ha]
      exact (hul _ _).trans (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk)))
  refine ⟨{
    carrier := {x : A | ∃ C : ℝ, ∀ n : ℕ, ‖x ^ n‖ ≤ C}
    mul_mem' := by
      rintro x y ⟨Cx, hCx⟩ ⟨Cy, hCy⟩
      have hCx0 : 0 ≤ Cx := le_trans (norm_nonneg _) (hCx 0)
      have hCy0 : 0 ≤ Cy := le_trans (norm_nonneg _) (hCy 0)
      refine ⟨Cx * Cy, fun n => ?_⟩
      rw [mul_pow]
      exact (norm_mul_le _ _).trans (mul_le_mul (hCx n) (hCy n) (norm_nonneg _) hCx0)
    one_mem' := by
      refine ⟨‖(1 : A)‖, fun n => ?_⟩
      rw [one_pow]
    add_mem' := by
      rintro x y ⟨Cx, hCx⟩ ⟨Cy, hCy⟩
      have hCx0 : 0 ≤ Cx := le_trans (norm_nonneg _) (hCx 0)
      have hCy0 : 0 ≤ Cy := le_trans (norm_nonneg _) (hCy 0)
      refine ⟨Cx * Cy, fun n => ?_⟩
      rw [add_pow]
      refine hsum (Finset.range (n + 1)) _ (Cx * Cy) (mul_nonneg hCx0 hCy0) fun k _ => ?_
      exact (hnat (n.choose k) (x ^ k * y ^ (n - k))).trans
        ((norm_mul_le _ _).trans (mul_le_mul (hCx k) (hCy (n - k)) (norm_nonneg _) hCx0))
    zero_mem' := by
      refine ⟨‖(1 : A)‖, fun n => ?_⟩
      cases n with
      | zero => simp
      | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
    neg_mem' := by
      rintro x ⟨Cx, hCx⟩
      refine ⟨Cx, fun n => ?_⟩
      rw [neg_pow]
      rcases neg_one_pow_eq_or A n with h | h <;> simp [h, hCx n]
  }, rfl⟩
