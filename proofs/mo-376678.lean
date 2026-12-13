import OMAStatements.S_mo_376678

open OMA.S_mo_376678

theorem OMA.solution : type_of% @OMA.S_mo_376678.main := by
  intro A _ D δ hδ
  have hS : ∀ (S : MvPolynomial ℕ A →+* A),
      (∀ a : A, S (MvPolynomial.C a) = a) →
      (∀ p : MvPolynomial ℕ A, S (δ p) = D (S p)) →
      (∀ n : ℕ, S (MvPolynomial.X n) = D^[n] (S (MvPolynomial.X 0))) ∧
      (∀ p : MvPolynomial ℕ A,
        S p = MvPolynomial.eval₂ (RingHom.id A) (fun n => D^[n] (S (MvPolynomial.X 0))) p) := by
    intro S hC hcomm
    have hX : ∀ n : ℕ, S (MvPolynomial.X n) = D^[n] (S (MvPolynomial.X 0)) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [← hδ n, hcomm, ih, Function.iterate_succ_apply']
    refine ⟨hX, ?_⟩
    have heq : S = MvPolynomial.eval₂Hom (RingHom.id A) (fun n => D^[n] (S (MvPolynomial.X 0))) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [hC]
      · intro n
        simp [hX n]
    intro p
    exact congrArg (fun f : MvPolynomial ℕ A →+* A => f p) heq
  refine ⟨hS, ?_, ?_⟩
  · intro S₁ S₂ hC₁ hcomm₁ hC₂ hcomm₂ h0
    refine RingHom.ext fun p => ?_
    rw [(hS S₁ hC₁ hcomm₁).2 p, (hS S₂ hC₂ hcomm₂).2 p, h0]
  · intro hD0 S P hcomm hP k
    induction k with
    | zero => exact hP
    | succ k ih =>
      rw [Function.iterate_succ_apply', hcomm, ih, hD0]
