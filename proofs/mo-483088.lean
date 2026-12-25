import OMAStatements.S_mo_483088
import Mathlib

open OMA.S_mo_483088

private noncomputable def seq (P : SeqN → Prop) : ℕ → SeqN
  | 0 => fun _ => 0
  | n + 1 => advance P n (seq P n)

private lemma advance_of_ne (P : SeqN → Prop) (n : ℕ) (s : SeqN) {i : ℕ} (hi : i ≠ n) :
    advance P n s i = s i := by
  unfold advance
  simp [Function.update_of_ne hi]

private lemma seq_stable (P : SeqN → Prop) (i k : ℕ) (hk : i + 1 ≤ k) :
    seq P k i = seq P (i + 1) i := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hne : i ≠ k := by omega
    calc
      seq P (k + 1) i = advance P k (seq P k) i := rfl
      _ = seq P k i := advance_of_ne P k (seq P k) hne
      _ = seq P (i + 1) i := ih

private lemma seq_extends (P : SeqN → Prop) (hex : ∃ y, P y) (n : ℕ) :
    ExtendsTo P (seq P n) n := by
  induction n with
  | zero =>
    obtain ⟨y, hy⟩ := hex
    exact ⟨y, hy, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    classical
    obtain ⟨y, hy, hagree⟩ := ih
    let Q : ℕ → Prop := fun d => ExtendsTo P (Function.update (seq P n) n d) (n + 1)
    have hQ : ∃ d, Q d := by
      refine ⟨y n, y, hy, ?_⟩
      intro i hi
      by_cases h : i = n
      · subst h; simp
      · rw [Function.update_of_ne h]
        exact hagree i (by omega)
    show ExtendsTo P (advance P n (seq P n)) (n + 1)
    unfold advance
    dsimp only
    split_ifs with h
    · exact Nat.find_spec h
    · exact (h hQ).elim

theorem OMA.solution : type_of% @OMA.S_mo_483088.main := by
  intro I rank A hclosed
  refine ⟨fun r n => seq (A r) (n + 1) n, ?_⟩
  intro x hex
  apply hclosed
  intro n
  obtain ⟨y, hy, hagree⟩ := seq_extends (A (rank x)) hex n
  refine ⟨y, hy, ?_⟩
  intro i hi
  rw [hagree i hi, seq_stable (A (rank x)) i n (by omega)]
