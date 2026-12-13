import OMAStatements.S_mo_347743

namespace OMA.P_mo_347743

open OMA.S_mo_347743

private lemma ti_iff_ind (M : DiscreteOrder) (C : Set (M.carrier → M.carrier → Prop))
    (hC : IsDelta0Closed M C) :
    (∀ R ∈ C, TI_omega2 M R) ↔
      (∀ R ∈ C, ∀ a, StrongInd M (fun b => R a b)) ∧
      (∀ R ∈ C, OrdInd M (fun a => ∀ b, R a b)) := by
  let _ : LinearOrder M.carrier := M.instLinearOrder
  constructor
  · intro hTI
    refine ⟨?_, ?_⟩
    · intro R hR a hprog
      have hR' : (fun _ b => R a b) ∈ C := hC.2 R hR a
      have hTI' := hTI (fun _ b => R a b) hR'
      have hall : ∀ x b, R a b := hTI' fun x b ih =>
        hprog b fun b' hb' => ih x b' (Or.inr ⟨rfl, hb'⟩)
      exact hall M.zero
    · intro R hR hbase hstep
      have hall : ∀ a b, R a b := hTI R hR fun a b ih => by
        rcases M.zero_or_succ a with rfl | ⟨a₀, rfl⟩
        · exact hbase b
        · have hprev : ∀ b', R a₀ b' := fun b' => ih a₀ b' (Or.inl (M.lt_succ a₀))
          exact hstep a₀ hprev b
      exact hall
  · rintro ⟨hStrong, hOrd⟩ R hR hprog
    let Rpre : M.carrier → M.carrier → Prop := fun a b => ∀ a', a' ≤ a → R a' b
    have hRpre : Rpre ∈ C := hC.1 R hR
    have hbase : ∀ b, Rpre M.zero b := by
      have hbase_R : ∀ b, R M.zero b := hStrong R hR M.zero fun b ih =>
        hprog M.zero b fun a' b' hlt => by
          rcases hlt with ha' | ⟨rfl, hb'⟩
          · exact absurd (M.zero_le a') (not_le_of_gt ha')
          · exact ih b' hb'
      intro b a' ha'
      have heq : a' = M.zero := le_antisymm ha' (M.zero_le a')
      rw [heq]
      exact hbase_R b
    have hstep : ∀ a, (∀ b, Rpre a b) → ∀ b, Rpre (M.succ a) b := by
      intro a ha
      have hsucc_R : ∀ b, R (M.succ a) b := hStrong R hR (M.succ a) fun b ih =>
        hprog (M.succ a) b fun a' b' hlt => by
          rcases hlt with ha' | ⟨rfl, hb'⟩
          · exact ha b' a' ((M.lt_succ_iff a' a).mp ha')
          · exact ih b' hb'
      intro b a' ha'
      rcases lt_or_eq_of_le ha' with hlt | rfl
      · exact ha b a' ((M.lt_succ_iff a' a).mp hlt)
      · exact hsucc_R b
    have hall : ∀ a b, Rpre a b := hOrd Rpre hRpre hbase hstep
    intro a b
    exact hall a b a le_rfl

-- Part 2: Non-vacuity witness M = ℕ ⊕ ℤ

private def nzLe : ℕ ⊕ Int → ℕ ⊕ Int → Prop
  | .inl n, .inl m => n ≤ m
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => a ≤ b

private def nzLt : ℕ ⊕ Int → ℕ ⊕ Int → Prop
  | .inl n, .inl m => n < m
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => a < b

private instance : DecidableRel nzLe
  | .inl n, .inl m => inferInstanceAs (Decidable (n ≤ m))
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isFalse (fun h => h)
  | .inr a, .inr b => inferInstanceAs (Decidable (a ≤ b))

private instance : DecidableRel nzLt
  | .inl n, .inl m => inferInstanceAs (Decidable (n < m))
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isFalse (fun h => h)
  | .inr a, .inr b => inferInstanceAs (Decidable (a < b))

private def nzLinearOrder : LinearOrder (ℕ ⊕ Int) where
  le := nzLe
  lt := nzLt
  le_refl x := by cases x <;> simp [nzLe]
  le_trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp_all [nzLe] <;> omega
  lt_iff_le_not_ge x y := by
    cases x <;> cases y <;> simp [nzLe, nzLt] <;> omega
  le_antisymm x y h1 h2 := by
    cases x <;> cases y <;> simp_all [nzLe] <;> omega
  le_total x y := by
    cases x <;> cases y <;> simp [nzLe] <;> omega
  toDecidableLE := fun a b => inferInstanceAs (Decidable (nzLe a b))
  toDecidableLT := fun a b => inferInstanceAs (Decidable (nzLt a b))
  toDecidableEq := inferInstance

private def nzSucc : ℕ ⊕ Int → ℕ ⊕ Int
  | .inl n => .inl (n + 1)
  | .inr z => .inr (z + 1)

private def nzOrder : DiscreteOrder where
  carrier := ℕ ⊕ Int
  instLinearOrder := nzLinearOrder
  zero := .inl 0
  succ := nzSucc
  zero_le x := by
    change nzLe (.inl 0) x
    cases x <;> simp [nzLe]
  lt_succ x := by
    change nzLt x (nzSucc x)
    cases x <;> simp [nzLt, nzSucc] <;> omega
  lt_succ_iff x y := by
    change nzLt x (nzSucc y) ↔ nzLe x y
    cases x <;> cases y <;> simp [nzLe, nzLt, nzSucc] <;> omega
  zero_or_succ x := by
    cases x with
    | inl n =>
      cases n with
      | zero => left; rfl
      | succ k => right; exact ⟨.inl k, rfl⟩
    | inr z =>
      right
      exact ⟨.inr (z - 1), by simp [nzSucc]⟩

private lemma nonvacuous_witness :
    ∃ (M : DiscreteOrder) (R : M.carrier → M.carrier → Prop),
      ¬ TI_omega2 M R ∧ ¬ OrdInd M (fun a => ∀ b, R a b) := by
  let R : (ℕ ⊕ Int) → (ℕ ⊕ Int) → Prop := fun a _ => ∃ n : ℕ, a = .inl n
  refine ⟨nzOrder, R, ?_, ?_⟩
  · intro hTI
    have hprog : ∀ a b, (∀ a' b', LexLT nzOrder (a', b') (a, b) → R a' b') → R a b := by
      intro a b ih
      cases a with
      | inl n => exact ⟨n, rfl⟩
      | inr z =>
        have hlt : LexLT nzOrder (.inr (z - 1), b) (.inr z, b) :=
          Or.inl (by show (z - 1 : Int) < z; omega)
        rcases ih (.inr (z - 1)) b hlt with ⟨n, hn⟩
        cases hn
    rcases hTI hprog (.inr 0) (.inl 0) with ⟨n, hn⟩
    cases hn
  · intro hOrd
    have hbase : ∀ b, R (.inl 0) b := fun _ => ⟨0, rfl⟩
    have hstep : ∀ a, (∀ b, R a b) → ∀ b, R (nzOrder.succ a) b := by
      intro a ha _
      rcases ha (.inl 0) with ⟨n, rfl⟩
      exact ⟨n + 1, rfl⟩
    rcases hOrd hbase hstep (.inr 0) (.inl 0) with ⟨n, hn⟩
    cases hn

end OMA.P_mo_347743

theorem OMA.solution : type_of% @OMA.S_mo_347743.main := by
  exact ⟨OMA.P_mo_347743.ti_iff_ind, OMA.P_mo_347743.nonvacuous_witness⟩
