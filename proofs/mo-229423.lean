import OMAStatements.S_mo_229423

-- Problem: Commutator map factors through the smash product G ∧ G (MathOverflow 229423)
-- Upstream: statements/mo-229423.lean (OMA.S_mo_229423.main)
-- Credit: @yhay81

open OMA.S_mo_229423

theorem OMA.solution : type_of% @OMA.S_mo_229423.main := by
  intro G _ _ _
  have hcont : Continuous (commutator G) := by
    unfold commutator
    exact (((continuous_fst.mul continuous_snd).mul
      (continuous_inv.comp continuous_fst)).mul (continuous_inv.comp continuous_snd))
  have hvanish : ∀ p : G × G, p.1 = 1 ∨ p.2 = 1 → commutator G p = 1 := by
    rintro ⟨x, y⟩ (rfl | rfl) <;> simp [commutator]
  refine ⟨hcont, ?_, ?_, ?_⟩
  · intro x y
    unfold commutator
    simp [mul_assoc]
  · intro x y
    unfold commutator Commute SemiconjBy
    constructor
    · intro h
      have h1 := congrArg (· * (y * x)) h
      simpa [mul_assoc] using h1
    · intro h
      rw [h]
      simp [mul_assoc]
  · refine ⟨Quotient.lift (commutator G) (fun p q hpq => ?_), ⟨?_, fun _ => rfl⟩, ?_⟩
    · rcases hpq with rfl | ⟨hp, hq⟩
      · rfl
      · rw [hvanish p hp, hvanish q hq]
    · exact continuous_quot_lift _ hcont
    · intro g ⟨_, hg⟩
      funext q
      induction q using Quotient.inductionOn with
      | h p => exact hg p
