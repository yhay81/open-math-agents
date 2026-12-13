import OMAStatements.S_mo_136580
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_136580

private lemma totalChips_add (a b : ℤ →₀ ℕ) :
    totalChips (a + b) = totalChips a + totalChips b := by
  unfold totalChips
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma totalChips_single (x : ℤ) (k : ℕ) :
    totalChips (Finsupp.single x k) = k := by
  unfold totalChips
  exact Finsupp.sum_single_index rfl

private lemma secondMoment_add (a b : ℤ →₀ ℕ) :
    secondMoment (a + b) = secondMoment a + secondMoment b := by
  unfold secondMoment
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

private lemma secondMoment_single (x : ℤ) (k : ℕ) :
    secondMoment (Finsupp.single x k) = (k : ℤ) * x ^ 2 := by
  unfold secondMoment
  exact Finsupp.sum_single_index (by simp)

private lemma single_le_of_le (c : ℤ →₀ ℕ) (x : ℤ) (hx : 2 ≤ c x) :
    Finsupp.single x 2 ≤ c := by
  intro y
  by_cases h : y = x
  · subst h
    simpa using hx
  · rw [Finsupp.single_eq_of_ne h]
    exact Nat.zero_le _

private lemma fire_eq (c : ℤ →₀ ℕ) (x s₁ s₂ : ℤ) (hx : 2 ≤ c x) :
    fire c x s₁ s₂ + Finsupp.single x 2 =
      c + Finsupp.single (x + s₁) 1 + Finsupp.single (x + s₂) 1 := by
  unfold fire
  have hle : Finsupp.single x 2 ≤ c := single_le_of_le c x hx
  have hsub : c - Finsupp.single x 2 + Finsupp.single x 2 = c :=
    tsub_add_cancel_of_le hle
  calc
    c - Finsupp.single x 2 + Finsupp.single (x + s₁) 1 + Finsupp.single (x + s₂) 1 +
        Finsupp.single x 2
      = (c - Finsupp.single x 2 + Finsupp.single x 2) + Finsupp.single (x + s₁) 1 +
          Finsupp.single (x + s₂) 1 := by ac_rfl
    _ = c + Finsupp.single (x + s₁) 1 + Finsupp.single (x + s₂) 1 := by rw [hsub]

theorem OMA.solution : type_of% @OMA.S_mo_136580.main := by
  intro c x hx
  have hstep : ∀ (s₁ s₂ : ℤ), (s₁ = -1 ∨ s₁ = 1) → (s₂ = -1 ∨ s₂ = 1) →
      totalChips (fire c x s₁ s₂) = totalChips c ∧
      secondMoment (fire c x s₁ s₂) = secondMoment c + 2 + 2 * (s₁ + s₂) * x := by
    intro s₁ s₂ hs₁ hs₂
    have heq := fire_eq c x s₁ s₂ hx
    constructor
    · have ht := congrArg totalChips heq
      simp only [totalChips_add, totalChips_single] at ht
      omega
    · have hm := congrArg secondMoment heq
      simp only [secondMoment_add, secondMoment_single] at hm
      push_cast at hm
      have hsq1 : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      have hsq2 : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
      have hlin : (secondMoment (fire c x s₁ s₂)) =
          secondMoment c + (x + s₁) ^ 2 + (x + s₂) ^ 2 - 2 * x ^ 2 := by
        linarith
      rw [hlin]
      calc
        secondMoment c + (x + s₁) ^ 2 + (x + s₂) ^ 2 - 2 * x ^ 2
          = secondMoment c + s₁ ^ 2 + s₂ ^ 2 + 2 * (s₁ + s₂) * x := by ring
        _ = secondMoment c + 1 + 1 + 2 * (s₁ + s₂) * x := by rw [hsq1, hsq2]
        _ = secondMoment c + 2 + 2 * (s₁ + s₂) * x := by ring
  refine ⟨hstep, ?_⟩
  have h1 := (hstep (-1) (-1) (Or.inl rfl) (Or.inl rfl)).2
  have h2 := (hstep (-1) 1 (Or.inl rfl) (Or.inr rfl)).2
  have h3 := (hstep 1 (-1) (Or.inr rfl) (Or.inl rfl)).2
  have h4 := (hstep 1 1 (Or.inr rfl) (Or.inr rfl)).2
  linarith
