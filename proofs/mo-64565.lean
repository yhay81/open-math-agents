import OMAStatements.S_mo_64565
import Mathlib.Algebra.Group.Int.Defs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64565.main) := by
  intro h
  let S : ℕ → ∀ _ : ℕ, AddSubgroup ℤ := fun i n => if n < i then ⊤ else ⊥
  have hmono : ∀ i j, i ≤ j → ∀ n : ℕ, S i n ≤ S j n := by
    intro i j hij n
    dsimp only [S]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact bot_le
    · exact le_rfl
  have hexh : ∀ (n : ℕ) (a : ℤ), ∃ i : ℕ, a ∈ S i n := by
    intro n a
    refine ⟨n + 1, ?_⟩
    simp [S]
  obtain ⟨i, hi⟩ := h ℕ (fun _ => ℤ) S hmono hexh (fun _ => 1)
  have hbad := hi i
  simp [S] at hbad
