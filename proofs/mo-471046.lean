import OMAStatements.S_mo_471046
import Mathlib

private lemma iter_map {α : Type*} [LinearOrder α] [SuccOrder α] [NoMaxOrder α]
    (f : α ≃o α) (l : α) (n : ℕ) :
    f (Order.succ^[n] l) = Order.succ^[n] (f l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact f.toInitialSeg.map_succ _

private lemma iter_unique {α : Type*} [LinearOrder α] [SuccOrder α] [NoMaxOrder α] :
    ∀ (n m : ℕ) (a b : α), Order.IsSuccPrelimit a → Order.IsSuccPrelimit b →
      Order.succ^[n] a = Order.succ^[m] b → n = m := by
  intro n
  induction n with
  | zero =>
    intro m a b ha _ e
    cases m with
    | zero => rfl
    | succ m =>
      rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at e
      subst e
      exact (Order.not_isSuccPrelimit_succ _ ha).elim
  | succ n ih =>
    intro m a b ha hb e
    cases m with
    | zero =>
      rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at e
      subst e
      exact (Order.not_isSuccPrelimit_succ _ hb).elim
    | succ m =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
      rw [ih m a b ha hb (Order.succ_injective e)]

theorem OMA.solution : type_of% @OMA.S_mo_471046.main := by
  intro α _ _ _ h f
  have hl : ∀ l : α, Order.IsSuccPrelimit l → Order.IsSuccPrelimit (f l) := fun l hl =>
    (f.toInitialSeg.isSuccPrelimit_apply_iff).2 hl
  refine ⟨fun l n hl' => ⟨f l, hl l hl', iter_map f l n⟩, fun x hx => ?_⟩
  obtain ⟨l, n, hl', rfl⟩ := h x
  rw [iter_map, ← Function.iterate_succ_apply' Order.succ] at hx
  have := iter_unique n (n + 1) (f l) l (hl l hl') hl' hx
  omega
