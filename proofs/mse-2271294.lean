import OMAStatements.S_mse_2271294
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  have hcost_snoc : ∀ (l : List V) (x y z : V),
      OMA.S_mse_2271294.cost D z x (l ++ [y]) =
        OMA.S_mse_2271294.cost D y x l + D y z := by
    intro l
    induction l with
    | nil => intro x y z; simp [OMA.S_mse_2271294.cost]
    | cons a as ih =>
      intro x y z
      simp only [List.cons_append, OMA.S_mse_2271294.cost, ih]
      ring
  have hcost_rev : ∀ (l : List V) (a b : V),
      OMA.S_mse_2271294.cost D a b l.reverse = OMA.S_mse_2271294.cost D b a l := by
    intro l
    induction l with
    | nil => intro a b; simp [OMA.S_mse_2271294.cost, hs b a]
    | cons x xs ih =>
      intro a b
      rw [List.reverse_cons, hcost_snoc, ih, OMA.S_mse_2271294.cost, hs x a]
      ring
  have hsplit : OMA.S_mse_2271294.before u v xs ∨ OMA.S_mse_2271294.before v u xs := by
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hu
    simp only [List.mem_append, List.mem_cons] at hv
    rcases hv with hva | hvu | hvb
    · obtain ⟨c, d, rfl⟩ := List.append_of_mem hva
      right; exact ⟨c, d, b, by simp [List.append_assoc]⟩
    · exact absurd hvu.symm hne
    · obtain ⟨c, d, rfl⟩ := List.append_of_mem hvb
      left; exact ⟨a, c, d, rfl⟩
  rcases hsplit with h | h
  · exact ⟨xs, List.Perm.refl _, h, rfl⟩
  · rcases h with ⟨a, b, c, rfl⟩
    refine ⟨(a ++ v :: (b ++ u :: c)).reverse, List.reverse_perm _, ?_, hcost_rev _ depot depot⟩
    exact ⟨c.reverse, b.reverse, a.reverse, by simp [List.reverse_append, List.append_assoc]⟩
