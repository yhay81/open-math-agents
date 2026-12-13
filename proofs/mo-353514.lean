import OMAStatements.S_mo_353514

namespace MO353514Proof

open OMA.S_mo_353514

private lemma size_ge_two (t : Term) : 2 ≤ size t := by
  cases t with
  | var n => simp only [size]; omega
  | lam u => simp only [size]; omega
  | app u v => simp only [size]; omega

private lemma size_ge_four_of_closed {t : Term} (hc : ClosedAt 0 t) : 4 ≤ size t := by
  cases t with
  | var n =>
    simp only [ClosedAt] at hc
    omega
  | lam u =>
    have := size_ge_two u
    simp only [size]
    omega
  | app u v =>
    have hu := size_ge_two u
    have hv := size_ge_two v
    simp only [size]
    omega

private lemma closed_size_ne_five {t : Term} (hc : ClosedAt 0 t) : size t ≠ 5 := by
  cases t with
  | var n =>
    simp only [ClosedAt] at hc
    omega
  | lam u =>
    simp only [size, ClosedAt] at hc ⊢
    cases u with
    | var n =>
      simp only [ClosedAt, size] at hc ⊢
      omega
    | lam v =>
      have := size_ge_two v
      simp only [size]
      omega
    | app v w =>
      have hv := size_ge_two v
      have hw := size_ge_two w
      simp only [size]
      omega
  | app u v =>
    simp only [ClosedAt, size] at hc ⊢
    have hu := size_ge_four_of_closed hc.1
    have hv := size_ge_four_of_closed hc.2
    omega

private lemma closed_size_four (t : Term) :
    ClosedAt 0 t ∧ size t = 4 ↔ t = .lam (.var 0) := by
  constructor
  · rintro ⟨hc, hs⟩
    cases t with
    | var n => simp only [ClosedAt] at hc; omega
    | lam u =>
      simp only [ClosedAt, size] at hc hs
      cases u with
      | var n =>
        simp only [ClosedAt, size] at hc hs
        have hn : n = 0 := by omega
        rw [hn]
      | lam v =>
        have := size_ge_two v
        simp only [size] at hs
        omega
      | app v w =>
        have hv := size_ge_two v
        have hw := size_ge_two w
        simp only [size] at hs
        omega
    | app u v =>
      simp only [ClosedAt, size] at hc hs
      have hu := size_ge_four_of_closed hc.1
      have hv := size_ge_four_of_closed hc.2
      omega
  · rintro rfl
    exact ⟨by simp [ClosedAt], rfl⟩

private lemma closed_size_six (t : Term) :
    ClosedAt 0 t ∧ size t = 6 ↔ t = .lam (.lam (.var 0)) := by
  constructor
  · rintro ⟨hc, hs⟩
    cases t with
    | var n => simp only [ClosedAt] at hc; omega
    | lam u =>
      simp only [ClosedAt, size] at hc hs
      cases u with
      | var n =>
        simp only [ClosedAt, size] at hc hs
        omega
      | lam v =>
        simp only [ClosedAt, size] at hc hs
        cases v with
        | var n =>
          simp only [ClosedAt, size] at hc hs
          have hn : n = 0 := by omega
          rw [hn]
        | lam w =>
          have := size_ge_two w
          simp only [size] at hs
          omega
        | app w₁ w₂ =>
          have h1 := size_ge_two w₁
          have h2 := size_ge_two w₂
          simp only [size] at hs
          omega
      | app v w =>
        have hv := size_ge_two v
        have hw := size_ge_two w
        simp only [size] at hs
        omega
    | app u v =>
      simp only [ClosedAt, size] at hc hs
      have hu := size_ge_four_of_closed hc.1
      have hv := size_ge_four_of_closed hc.2
      omega
  · rintro rfl
    exact ⟨by simp [ClosedAt], rfl⟩

private lemma closed_size_seven (t : Term) :
    ClosedAt 0 t ∧ size t = 7 ↔ t = .lam (.lam (.var 1)) := by
  constructor
  · rintro ⟨hc, hs⟩
    cases t with
    | var n => simp only [ClosedAt] at hc; omega
    | lam u =>
      simp only [ClosedAt, size] at hc hs
      cases u with
      | var n =>
        simp only [ClosedAt, size] at hc hs
        omega
      | lam v =>
        simp only [ClosedAt, size] at hc hs
        cases v with
        | var n =>
          simp only [ClosedAt, size] at hc hs
          have hn : n = 1 := by omega
          rw [hn]
        | lam w =>
          have := size_ge_two w
          simp only [size] at hs
          omega
        | app w₁ w₂ =>
          have h1 := size_ge_two w₁
          have h2 := size_ge_two w₂
          simp only [size] at hs
          omega
      | app v w =>
        have hv := size_ge_two v
        have hw := size_ge_two w
        simp only [size] at hs
        omega
    | app u v =>
      simp only [ClosedAt, size] at hc hs
      have hu := size_ge_four_of_closed hc.1
      have hv := size_ge_four_of_closed hc.2
      omega
  · rintro rfl
    exact ⟨by simp [ClosedAt], rfl⟩

private lemma isNormal_var (n : ℕ) : IsNormal (.var n) := by
  intro u h
  cases h

private lemma isNormal_lam {t : Term} (h : IsNormal t) : IsNormal (.lam t) := by
  intro u hs
  cases hs with
  | lam hs' => exact h _ hs'

private lemma omega_step_self : Step omegaTerm omegaTerm := by
  have hsub : subst 0 (.lam (.app (.var 0) (.var 0))) (.app (.var 0) (.var 0)) = omegaTerm := rfl
  rw [← hsub]
  exact Step.beta (.app (.var 0) (.var 0)) (.lam (.app (.var 0) (.var 0)))

private lemma omega_step_unique {u : Term} (h : Step omegaTerm u) : u = omegaTerm := by
  cases h with
  | beta => rfl
  | appL h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appL h3 => cases h3
      | appR h3 => cases h3
  | appR h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appL h3 => cases h3
      | appR h3 => cases h3

private theorem main_proof :
    (∀ t : Term, ClosedAt 0 t → size t ≠ 0 ∧ size t ≠ 1 ∧ size t ≠ 2 ∧ size t ≠ 3 ∧ size t ≠ 5) ∧
    (∀ t : Term, ClosedAt 0 t ∧ size t = 4 ↔ t = .lam (.var 0)) ∧
    IsNormal (.lam (.var 0)) ∧
    (∀ t : Term, ClosedAt 0 t ∧ size t = 6 ↔ t = .lam (.lam (.var 0))) ∧
    IsNormal (.lam (.lam (.var 0))) ∧
    (∀ t : Term, ClosedAt 0 t ∧ size t = 7 ↔ t = .lam (.lam (.var 1))) ∧
    IsNormal (.lam (.lam (.var 1))) ∧
    (ClosedAt 0 omegaTerm ∧ size omegaTerm = 18 ∧
      (∀ u : Term, Relation.ReflTransGen Step omegaTerm u → u = omegaTerm) ∧
      ¬ ∃ u : Term, Relation.ReflTransGen Step omegaTerm u ∧ IsNormal u) := by
  have hreach : ∀ u : Term, Relation.ReflTransGen Step omegaTerm u → u = omegaTerm := by
    intro u hr
    induction hr with
    | refl => rfl
    | tail _ hstep ih =>
      rw [ih] at hstep
      exact omega_step_unique hstep
  refine ⟨?_, closed_size_four, isNormal_lam (isNormal_var 0),
    closed_size_six, isNormal_lam (isNormal_lam (isNormal_var 0)),
    closed_size_seven, isNormal_lam (isNormal_lam (isNormal_var 1)),
    ?_, rfl, hreach, ?_⟩
  · intro t hc
    have h4 := size_ge_four_of_closed hc
    have h5 := closed_size_ne_five hc
    omega
  · simp [omegaTerm, ClosedAt]
  · rintro ⟨u, hr, hnorm⟩
    rw [hreach u hr] at hnorm
    exact hnorm omegaTerm omega_step_self

end MO353514Proof

theorem OMA.solution : type_of% @OMA.S_mo_353514.main := MO353514Proof.main_proof
