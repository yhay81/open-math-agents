import OMAStatements.S_mo_182948
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n
  induction n with
  | zero =>
      rintro f ⟨i, hi, hit⟩ ⟨j, hj, hjf⟩
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0 hj0
      rw [hit] at hjf
      exact absurd hjf (by decide)
  | succ n ih =>
      rintro f ⟨i, hi, hit⟩ ⟨j, hj, hjf⟩
      by_cases hlast : f n ≠ f (n + 1)
      · exact ⟨n, by omega, hlast⟩
      · push Not at hlast
        have ht : ∃ i' ≤ n, f i' = true := by
          by_cases h : i ≤ n
          · exact ⟨i, h, hit⟩
          · have : i = n + 1 := by omega
            subst this
            exact ⟨n, le_rfl, hlast.trans hit⟩
        have hf : ∃ j' ≤ n, f j' = false := by
          by_cases h : j ≤ n
          · exact ⟨j, h, hjf⟩
          · have : j = n + 1 := by omega
            subst this
            exact ⟨n, le_rfl, hlast.trans hjf⟩
        obtain ⟨k, hk, hne⟩ := ih f ht hf
        exact ⟨k, by omega, hne⟩
