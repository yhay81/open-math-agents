import OMAStatements.S_mo_485323
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_485323.main := by
  intro G V _ _ _ ρ
  constructor
  · intro χ
    let W : Submodule ℂ V :=
      { carrier := {v | ∀ g, ρ g v = (χ g : ℂ) • v}
        zero_mem' := fun g ↦ by simp
        add_mem' := fun {a b} ha hb g ↦ by rw [map_add, ha g, hb g, smul_add]
        smul_mem' := fun c {a} ha g ↦ by rw [map_smul, ha g, smul_comm] }
    exact ⟨W, fun _ ↦ Iff.rfl⟩
  · classical
    intro S
    suffices h : ∀ n : ℕ, ∀ (S : Finset (G →* ℂˣ)), S.card = n →
        ∀ f : (G →* ℂˣ) → V, (∀ χ ∈ S, ∀ g : G, ρ g (f χ) = (χ g : ℂ) • f χ) →
          ∑ χ ∈ S, f χ = 0 → ∀ χ ∈ S, f χ = 0 by
      exact h S.card S rfl
    intro n
    induction n with
    | zero =>
      intro S hcard _ _ _ χ hχ
      exact absurd hχ (by simp [Finset.card_eq_zero.mp hcard])
    | succ k ih =>
      intro S hcard f hf hsum χ hχ
      by_cases hk : k = 0
      · subst hk
        have hsing : S = {χ} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
          rw [ha] at hχ ⊢
          simp only [Finset.mem_singleton] at hχ
          rw [hχ]
        rw [hsing, Finset.sum_singleton] at hsum
        exact hsum
      · have hgt : 1 < S.card := by omega
        have hne : (S.erase χ).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hχ]
          omega
        obtain ⟨χ₁, hχ₁E⟩ := hne
        have hχ₁S : χ₁ ∈ S := Finset.mem_of_mem_erase hχ₁E
        have hne_ch : χ₁ ≠ χ := Finset.ne_of_mem_erase hχ₁E
        have hex_g : ∃ g : G, χ₁ g ≠ χ g := by
          by_contra hall
          push Not at hall
          exact hne_ch (MonoidHom.ext hall)
        obtain ⟨g, hg⟩ := hex_g
        let f' : (G →* ℂˣ) → V := fun ψ ↦ ((ψ g : ℂ) - (χ₁ g : ℂ)) • f ψ
        have hsum' : ∑ ψ ∈ S.erase χ₁, f' ψ = 0 := by
          have happly : ρ g (∑ ψ ∈ S, f ψ) - (χ₁ g : ℂ) • (∑ ψ ∈ S, f ψ) = 0 := by
            rw [hsum, map_zero, smul_zero, sub_zero]
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at happly
          have hrw : ∑ ψ ∈ S, (ρ g (f ψ) - (χ₁ g : ℂ) • f ψ) = ∑ ψ ∈ S, f' ψ := by
            refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
            rw [hf ψ hψ g, ← sub_smul]
          rw [hrw, ← Finset.add_sum_erase S f' hχ₁S] at happly
          have hz : f' χ₁ = 0 := by simp [f']
          simpa [hz] using happly
        have hf' : ∀ ψ ∈ S.erase χ₁, ∀ h : G, ρ h (f' ψ) = (ψ h : ℂ) • f' ψ := by
          intro ψ hψ h
          dsimp only [f']
          rw [map_smul, hf ψ (Finset.mem_of_mem_erase hψ) h, smul_comm]
        have hcardE : (S.erase χ₁).card = k := by
          rw [Finset.card_erase_of_mem hχ₁S, hcard]; omega
        have hχE : χ ∈ S.erase χ₁ := Finset.mem_erase.mpr ⟨hne_ch.symm, hχ⟩
        have hf'χ : f' χ = 0 := ih (S.erase χ₁) hcardE f' hf' hsum' χ hχE
        have hdiff_ne : (χ g : ℂ) - (χ₁ g : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (fun heq ↦ hg (Units.ext heq.symm))
        exact (smul_eq_zero.mp hf'χ).resolve_left hdiff_ne
