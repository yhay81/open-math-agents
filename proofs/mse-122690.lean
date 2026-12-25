import OMAStatements.S_mse_122690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  intro L M P Q A B ha1 ha0 hb1 hb0 x answer
  have hA : ∀ a : Bool, (if a then L x else ¬ L x) ↔
      ∃ u : OMA.S_mse_122690.Bits, u.length ≤ P.eval x.length ∧ A a x u = true := by
    intro a; cases a
    · exact ha0 x
    · exact ha1 x
  have hB : ∀ b : Bool, (if b then M x else ¬ M x) ↔
      ∃ v : OMA.S_mse_122690.Bits, v.length ≤ Q.eval x.length ∧ B b x v = true := by
    intro b; cases b
    · exact hb0 x
    · exact hb1 x
  have heval : (P + Q + Polynomial.C 2).eval x.length = P.eval x.length + Q.eval x.length + 2 := by
    simp [Polynomial.eval_add]
  rw [heval]
  constructor
  · intro h
    by_cases hL : L x <;> by_cases hM : M x <;> cases answer
    · obtain ⟨u, hu, hAu⟩ := (ha1 x).mp hL
      obtain ⟨v, hv, hBv⟩ := (hb1 x).mp hM
      exact ⟨u, v, true, true, hu, hv, by omega, by simp [OMA.S_mse_122690.combine, hAu, hBv]⟩
    · simp_all
    · simp_all
    · obtain ⟨u, hu, hAu⟩ := (ha1 x).mp hL
      obtain ⟨v, hv, hBv⟩ := (hb0 x).mp hM
      exact ⟨u, v, true, false, hu, hv, by omega, by simp [OMA.S_mse_122690.combine, hAu, hBv]⟩
    · simp_all
    · obtain ⟨u, hu, hAu⟩ := (ha0 x).mp hL
      obtain ⟨v, hv, hBv⟩ := (hb1 x).mp hM
      exact ⟨u, v, false, true, hu, hv, by omega, by simp [OMA.S_mse_122690.combine, hAu, hBv]⟩
    · obtain ⟨u, hu, hAu⟩ := (ha0 x).mp hL
      obtain ⟨v, hv, hBv⟩ := (hb0 x).mp hM
      exact ⟨u, v, false, false, hu, hv, by omega, by simp [OMA.S_mse_122690.combine, hAu, hBv]⟩
    · simp_all
  · rintro ⟨u, v, a, b, hu, hv, _, hcomb⟩
    simp only [OMA.S_mse_122690.combine, Bool.and_eq_true, beq_iff_eq] at hcomb
    have hL' := (hA a).mpr ⟨u, hu, hcomb.1.2⟩
    have hM' := (hB b).mpr ⟨v, hv, hcomb.2⟩
    cases a <;> cases b <;> cases answer <;> simp_all
