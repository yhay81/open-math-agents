import OMAStatements.S_mo_436951
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436951.main := by
  intro C unit X sum tensor hX ⟨d, hunit, hsum, htensor⟩
  have h := congrArg d hX
  rw [htensor, hsum, hunit] at h
  have hd : ∀ n : ℕ, n * n ≠ 1 + n := by
    intro n
    rcases n with _ | _ | n <;> nlinarith
  exact hd (d X) h
