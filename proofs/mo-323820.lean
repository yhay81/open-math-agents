import OMAStatements.S_mo_323820
import Mathlib

open OMA.S_mo_323820

theorem OMA.solution : type_of% @OMA.S_mo_323820.main := by
  intro A B _ _ u v m n mono f hf ht hm
  refine ⟨ev f v n, ⟨fun _ => rfl, rfl, fun _ _ => rfl, ?_⟩, ?_⟩
  · have hbisim : ∀ e : ExprM A,
        f (ev id u m e) ≤ ev f v n e ∧ ev f v n e ≤ f (ev id u m e) := by
      intro e
      induction e with
      | atom a => exact ⟨le_rfl, le_rfl⟩
      | unit => exact ht
      | pair a b iha ihb =>
        dsimp only [ev]
        constructor
        · exact (hm _ _).1.trans (mono _ _ _ _ iha.1 ihb.1)
        · exact (mono _ _ _ _ iha.2 ihb.2).trans (hm _ _).2
    intro a b hab
    exact (hbisim a).2.trans ((hf hab).trans (hbisim b).1)
  · rintro F ⟨hat, hunit, hpair, _⟩
    funext e
    induction e with
    | atom a => exact hat a
    | unit => exact hunit
    | pair a b iha ihb => simp [ev, hpair, iha, ihb]
