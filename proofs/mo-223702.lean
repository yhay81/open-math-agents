import OMAStatements.S_mo_223702

open OMA.S_mo_223702

private lemma newton_vanish {R : Type*} [CommRing R] [Algebra ℚ R] (p s : ℕ → R)
    (hrec : ∀ k : ℕ, 1 ≤ k →
      s k + (∑ j ∈ Finset.Ico 1 k, (-1 : R) ^ j * p j * s (k - j)) +
        (-1 : R) ^ k * (k : R) * p k = 0)
    (hp : ∀ k : ℕ, 1 ≤ k → p k = 0) :
    ∀ k : ℕ, 1 ≤ k → s k = 0 := by
  intro k hk
  have hrec_k := hrec k hk
  have hsum0 : ∑ j ∈ Finset.Ico 1 k, (-1 : R) ^ j * p j * s (k - j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [hp j hj1, mul_zero, zero_mul]
  rw [hsum0, hp k hk, add_zero, mul_zero, add_zero] at hrec_k
  exact hrec_k

theorem OMA.solution : type_of% @OMA.S_mo_223702.main := by
  refine ⟨fun p s hrec hp => newton_vanish p s hrec hp, ?_⟩
  intro A _ R _ _ ph hph_inj hph0 a p ha0 hrec hp
  have hph_pos : ∀ k : ℕ, 1 ≤ k → ph (toRat a) k = 0 :=
    newton_vanish p (ph (toRat a)) hrec hp
  have hph_eq : ph (toRat a) = ph (toRat (0 : A)) := by
    rw [hph0]
    ext k
    rcases k with _ | k
    · exact ha0
    · exact hph_pos (k + 1) (Nat.succ_pos k)
  have hrat_eq : toRat a = toRat (0 : A) := hph_inj hph_eq
  have hrel : (ratSetoid A).r (a, 1) (0, 1) := Quotient.exact hrat_eq
  rcases hrel with ⟨r, hr⟩
  refine ⟨r.1 * (1 : ℕ+).1, Nat.mul_pos r.2 (1 : ℕ+).2, ?_⟩
  simpa using hr
