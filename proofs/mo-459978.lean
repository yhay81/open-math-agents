import OMAStatements.S_mo_459978
import Mathlib

open OMA.S_mo_459978 in
theorem OMA.solution : type_of% @OMA.S_mo_459978.main := by
  intro V _ F hmono ⟨l, hl⟩ ⟨u, hu⟩ hstep
  have hpos : ∀ k : ℕ, F k = ⊤ → F 0 = ⊤ := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih =>
      intro h
      apply ih
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ F ((k : ℤ) + 1) := h ▸ trivial
      have := (hstep ((k : ℤ) + 1) (by omega)).1 x hx (zero_mem _)
      simpa using this
  have hneg : ∀ k : ℕ, F (-(k : ℤ) - 1) = ⊥ → F (-1) = ⊥ := by
    intro k
    induction k with
    | zero => intro h; simpa using h
    | succ k ih =>
      intro h
      apply ih
      rw [eq_bot_iff]
      intro y hy
      have hy' : y ∈ F (-((k : ℤ) + 1)) := by simpa [show -((k : ℤ) + 1) = -(k : ℤ) - 1 by omega] using hy
      rcases (hstep ((k : ℤ) + 1) (by omega)).2 y hy' with ⟨_, _, hsub⟩
      have : y ∈ F (-(((k + 1 : ℕ) : ℤ)) - 1) := by
        simpa [show -(((k + 1 : ℕ) : ℤ)) - 1 = -((k : ℤ) + 1) - 1 by omega] using hsub
      exact h ▸ this
  refine ⟨?_, ?_⟩
  · have hbot : F (-(l.natAbs : ℤ) - 1) = ⊥ :=
      le_bot_iff.mp (hl ▸ hmono (by omega : -(l.natAbs : ℤ) - 1 ≤ l))
    exact hneg l.natAbs hbot
  · have htop : F (u.natAbs : ℤ) = ⊤ :=
      top_le_iff.mp (hu ▸ hmono (by omega : u ≤ (u.natAbs : ℤ)))
    exact hpos u.natAbs htop
