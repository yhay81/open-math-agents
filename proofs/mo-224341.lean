import OMAStatements.S_mo_224341
import Mathlib

open OMA.S_mo_224341 in
theorem OMA.solution : type_of% @OMA.S_mo_224341.main := by
  intro a b
  have huniv : (Finset.univ : Finset (Bool × Bool)) = {(true, true), (true, false), (false, true), (false, false)} := by
    decide
  have hval : ∀ v : Bool × Bool, form a b v = if v.1 == v.2 then 2 * b else -2 * b := by
    rintro ⟨x, y⟩
    cases x <;> cases y <;> simp [form, sign] <;> ring
  unfold count
  rw [huniv]
  by_cases hb0 : b = 0
  · subst hb0
    simp only [hval, mul_zero, ite_self, le_refl, Finset.filter_true,
      ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have : ({(true, true), (true, false), (false, true), (false, false)} : Finset (Bool × Bool)).card = 4 := by decide
    omega
  · rcases lt_or_gt_of_ne hb0 with hb | hb
    · have hf : ({(true, true), (true, false), (false, true), (false, false)} : Finset (Bool × Bool)).filter
          (fun v => 0 ≤ form a b v) = {(true, false), (false, true)} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hval]
        rcases v with ⟨x, y⟩
        cases x <;> cases y <;> simp <;> linarith
      rw [hf]
      have hc : ({(true, false), (false, true)} : Finset (Bool × Bool)).card = 2 := by decide
      exact ⟨by omega, fun _ => hc⟩
    · have hf : ({(true, true), (true, false), (false, true), (false, false)} : Finset (Bool × Bool)).filter
          (fun v => 0 ≤ form a b v) = {(true, true), (false, false)} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hval]
        rcases v with ⟨x, y⟩
        cases x <;> cases y <;> simp <;> linarith
      rw [hf]
      have hc : ({(true, true), (false, false)} : Finset (Bool × Bool)).card = 2 := by decide
      exact ⟨by omega, fun _ => hc⟩
