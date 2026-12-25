import OMAStatements.S_mo_301691
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  intro R _ s
  open OMA.S_mo_301691 in
  constructor
  · intro x; funext k; rfl
  · refine ⟨s.sup id + 1, by omega, ?_⟩
    intro n hn x
    have hiter : ∀ (m : ℕ) (y : ℕ → R) (k : ℕ), (backward^[m]) y k = y (k + m) := by
      intro m
      induction m with
      | zero => intro y k; simp
      | succ m ih =>
        intro y k
        rw [Function.iterate_succ_apply, ih]
        change y (k + m + 1) = y (k + (m + 1))
        rw [Nat.add_assoc]
    funext k
    rw [hiter]
    change projection s x (k + n) = 0
    unfold projection
    rw [if_neg]
    intro hmem
    have hle : k + n ≤ s.sup id := Finset.le_sup (f := id) hmem
    omega
