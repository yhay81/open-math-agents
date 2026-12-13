import OMAStatements.S_mo_143481

namespace MO143481Proof

open OMA.S_mo_143481

private theorem main_proof :
    IsHereditary InductiveReals ∧
    (∀ S : Set ℝ, IsHereditary S → InductiveReals ⊆ S) ∧
    (∀ r : ℝ, r ∈ InductiveReals ↔ ∃ n : ℕ, (n : ℝ) = r) := by
  have hhered : IsHereditary InductiveReals := by
    refine ⟨fun S hS => hS.1, fun x hx S hS => hS.2 x (hx S hS)⟩
  have hleast : ∀ S : Set ℝ, IsHereditary S → InductiveReals ⊆ S :=
    fun S hS _ hr => hr S hS
  have hnat_hered : IsHereditary {r : ℝ | ∃ n : ℕ, (n : ℝ) = r} := by
    refine ⟨⟨0, Nat.cast_zero⟩, ?_⟩
    rintro x ⟨n, rfl⟩
    exact ⟨n + 1, by push_cast; rfl⟩
  refine ⟨hhered, hleast, ?_⟩
  intro r
  constructor
  · intro hr
    exact hr _ hnat_hered
  · rintro ⟨n, rfl⟩ S hS
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact hS.1
    | succ k ih =>
      rw [Nat.cast_succ]
      exact hS.2 _ ih

end MO143481Proof

theorem OMA.solution : type_of% @OMA.S_mo_143481.main := MO143481Proof.main_proof
