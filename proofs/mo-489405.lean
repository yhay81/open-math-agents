import OMAStatements.S_mo_489405
import Mathlib.Data.Set.Countable
import Mathlib.Order.Directed

open OMA.S_mo_489405

theorem OMA.solution : type_of% @OMA.S_mo_489405.main := by
  intro P _
  constructor
  · intro hclosed D hne hcount hdir
    obtain ⟨d, hd⟩ := hcount.exists_eq_range hne
    have hd_mem : ∀ n : ℕ, d n ∈ D := fun n => hd ▸ Set.mem_range_self n
    have hstep : ∀ (x : {p : P // p ∈ D}) (n : ℕ),
        ∃ y : {p : P // p ∈ D}, y.val ≤ x.val ∧ y.val ≤ d n := by
      intro x n
      obtain ⟨z, hzD, hzx, hzn⟩ := hdir x.val x.property (d n) (hd_mem n)
      exact ⟨⟨z, hzD⟩, hzx, hzn⟩
    let next : {p : P // p ∈ D} → ℕ → {p : P // p ∈ D} :=
      fun x n => Classical.choose (hstep x n)
    have hnext_le_prev : ∀ x n, (next x n).val ≤ x.val :=
      fun x n => (Classical.choose_spec (hstep x n)).1
    have hnext_le_d : ∀ x n, (next x n).val ≤ d n :=
      fun x n => (Classical.choose_spec (hstep x n)).2
    let p : ℕ → {x : P // x ∈ D} :=
      Nat.rec ⟨d 0, hd_mem 0⟩ (fun n prev => next prev (n + 1))
    have hp_step : ∀ n : ℕ, (p (n + 1)).val ≤ (p n).val :=
      fun n => hnext_le_prev (p n) (n + 1)
    have hp_anti : Antitone (fun n => (p n).val) :=
      antitone_nat_of_succ_le hp_step
    obtain ⟨q, hq⟩ := hclosed (fun n => (p n).val) hp_anti
    refine ⟨q, fun x hx => ?_⟩
    rw [hd] at hx
    obtain ⟨n, rfl⟩ := hx
    cases n with
    | zero => exact hq 0
    | succ k => exact (hq (k + 1)).trans (hnext_le_d (p k) (k + 1))
  · intro hdir f hf
    have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
    have hcount : (Set.range f).Countable := Set.countable_range f
    have hdir_range : DirectedOn (· ≥ ·) (Set.range f) := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨f (max m n), ⟨max m n, rfl⟩, hf (le_max_left m n), hf (le_max_right m n)⟩
    obtain ⟨q, hq⟩ := hdir (Set.range f) hne hcount hdir_range
    exact ⟨q, fun n => hq (f n) (Set.mem_range_self n)⟩
