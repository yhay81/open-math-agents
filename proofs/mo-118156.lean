import OMAStatements.S_mo_118156
import Mathlib.Tactic.Linarith

private lemma eisenstein_even {a b : ℤ} (h : (a ^ 2 - a * b + b ^ 2) % 2 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 := by
  have ha := Int.emod_two_eq a
  have hb := Int.emod_two_eq b
  have hmod : (a ^ 2 - a * b + b ^ 2) % 2 =
      ((a % 2) ^ 2 - (a % 2) * (b % 2) + (b % 2) ^ 2) % 2 := by
    simp [sq, Int.add_emod, Int.sub_emod, Int.mul_emod]
  rw [hmod] at h
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at h ⊢

private lemma descent :
    ∀ (N : ℕ) (a b c d : ℤ),
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2).toNat = N →
      a ^ 2 - a * b + b ^ 2 = 2 * (c ^ 2 - c * d + d ^ 2) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a b c d hN heq
    by_cases h0 : N = 0
    · subst h0
      have hle : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 0 := by omega
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · have hab_mod : (a ^ 2 - a * b + b ^ 2) % 2 = 0 := by omega
      obtain ⟨ha, hb⟩ := eisenstein_even hab_mod
      obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
      have heq1 : c ^ 2 - c * d + d ^ 2 = 2 * (a' ^ 2 - a' * b' + b' ^ 2) := by linarith
      have hcd_mod : (c ^ 2 - c * d + d ^ 2) % 2 = 0 := by omega
      obtain ⟨hc, hd⟩ := eisenstein_even hcd_mod
      obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
      obtain ⟨d', rfl⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
      have heq2 : a' ^ 2 - a' * b' + b' ^ 2 = 2 * (c' ^ 2 - c' * d' + d' ^ 2) := by linarith
      have hsum : (2 * a') ^ 2 + (2 * b') ^ 2 + (2 * c') ^ 2 + (2 * d') ^ 2 =
          4 * (a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2) := by nlinarith
      have hnonneg : 0 ≤ a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 := by nlinarith
      have hlt : (a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2).toNat < N := by omega
      obtain ⟨ha', hb', hc', hd'⟩ := ih _ hlt a' b' c' d' rfl heq2
      exact ⟨by omega, by omega, by omega, by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_118156.main := by
  intro a b c d heq
  exact descent _ a b c d rfl heq
