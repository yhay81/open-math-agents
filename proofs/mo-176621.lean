import OMAStatements.S_mo_176621
import Mathlib

open OMA.S_mo_176621

theorem OMA.solution : type_of% @OMA.S_mo_176621.main := by
  intro X step hsym
  have htrans : ∀ {k₁ k₂ : ℕ} {x y z : X},
      ReachIn step k₁ x y → ReachIn step k₂ y z → ReachIn step (k₁ + k₂) x z := by
    intro k₁ k₂ x y z h₁ h₂
    induction h₂ with
    | refl _ => simpa using h₁
    | tail _ hstep ih =>
        exact ReachIn.tail (ih h₁) hstep
  have hrev : ∀ {k : ℕ} {x y : X}, ReachIn step k x y → ReachIn step k y x := by
    intro k x y h
    induction h with
    | refl z => exact ReachIn.refl z
    | tail _ hstep ih =>
        have h1 : ReachIn step 1 _ _ := ReachIn.tail (ReachIn.refl _) (hsym _ _ hstep)
        have h2 := htrans h1 ih
        simpa [add_comm] using h2
  have hself : ∀ x : X, thomDist step x x = 0 := fun x =>
    Nat.eq_zero_of_le_zero (Nat.sInf_le (ReachIn.refl x))
  have hzero : ∀ x y : X, (∃ k : ℕ, ReachIn step k x y) → (thomDist step x y = 0 ↔ x = y) := by
    intro x y hreach
    constructor
    · intro h0
      have hmem : thomDist step x y ∈ { k : ℕ | ReachIn step k x y } :=
        Nat.sInf_mem hreach
      rw [h0] at hmem
      cases hmem
      rfl
    · rintro rfl; exact hself x
  have hsymd : ∀ x y : X, thomDist step x y = thomDist step y x := by
    intro x y
    unfold thomDist
    congr 1
    ext k
    exact ⟨hrev, hrev⟩
  have htri : ∀ x y z : X, (∃ k : ℕ, ReachIn step k x y) → (∃ k : ℕ, ReachIn step k y z) →
      thomDist step x z ≤ thomDist step x y + thomDist step y z := by
    intro x y z hxy hyz
    have hm1 : ReachIn step (thomDist step x y) x y := Nat.sInf_mem hxy
    have hm2 : ReachIn step (thomDist step y z) y z := Nat.sInf_mem hyz
    exact Nat.sInf_le (htrans hm1 hm2)
  refine ⟨hself, hzero, hsymd, htri, ?_⟩
  intro g₀ g₁ f hg hf
  have hg' : ∃ k : ℕ, ReachIn step k g₁ g₀ := by
    rcases hg with ⟨k, hk⟩; exact ⟨k, hrev hk⟩
  have hf₁ : ∃ k : ℕ, ReachIn step k g₁ f := by
    rcases hg' with ⟨k₁, hk₁⟩
    rcases hf with ⟨k₂, hk₂⟩
    exact ⟨k₁ + k₂, htrans hk₁ hk₂⟩
  have h1 := htri g₁ g₀ f hg' hf
  have h2 := htri g₀ g₁ f hg hf₁
  rw [hsymd g₁ g₀] at h1
  rw [abs_le]
  omega
