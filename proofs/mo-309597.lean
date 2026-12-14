import OMAStatements.S_mo_309597
import Mathlib.Data.Fintype.Pigeonhole

theorem OMA.solution : type_of% @OMA.S_mo_309597.main := by
  intro m k _ hk c a hrec
  let w : ℕ → (Fin k → ZMod m) := fun n i => a (n + i.val)
  obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite w
  have hlt : ∃ N p : ℕ, 0 < p ∧ w (N + p) = w N := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨n₁, n₂ - n₁, by omega, ?_⟩
      rw [Nat.add_sub_cancel' h.le]
      exact heq.symm
    · refine ⟨n₂, n₁ - n₂, by omega, ?_⟩
      rw [Nat.add_sub_cancel' h.le]
      exact heq
  rcases hlt with ⟨N, p, hp, hwp⟩
  refine ⟨N, p, hp, ?_⟩
  have hshift : ∀ r : ℕ, a (N + r + p) = a (N + r) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases hr : r < k
      · have hi := congrFun hwp ⟨r, hr⟩
        dsimp only [w] at hi
        simpa [Nat.add_right_comm] using hi
      · have hge : k ≤ r := Nat.le_of_not_lt hr
        obtain ⟨s, rfl⟩ : ∃ s, r = s + k := ⟨r - k, by omega⟩
        have h1 : N + (s + k) + p = (N + s + p) + k := by omega
        have h2 : N + (s + k) = (N + s) + k := by omega
        rw [h1, h2, hrec (N + s + p), hrec (N + s)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hlt_i : s + i.val < s + k := Nat.add_lt_add_left i.isLt s
        have hih := ih (s + i.val) hlt_i
        have h3 : N + s + p + i.val = N + (s + i.val) + p := by omega
        have h4 : N + s + i.val = N + (s + i.val) := by omega
        rw [h3, h4, hih]
  intro n hn
  obtain ⟨r, rfl⟩ : ∃ r, n = N + r := ⟨n - N, by omega⟩
  exact hshift r
