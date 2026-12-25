import OMAStatements.S_mo_164172
import Mathlib

open OMA.S_mo_164172

theorem OMA.solution : type_of% @OMA.S_mo_164172.main := by
  have hcardSL : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
    decide
  have hcardG0 : Nat.card gamma0Subgroup = 2 := by
    let m1 : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![1, 1], ![0, 1]]
    have hm1_det : m1.det = 1 := by
      rw [Matrix.det_fin_two]; decide
    let g1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) := ⟨m1, hm1_det⟩
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    let e : gamma0Subgroup ≃ Bool := {
      toFun := fun g => g.1.1 0 1 == 1
      invFun := fun b => if b then ⟨g1, rfl⟩ else ⟨1, rfl⟩
      left_inv := fun g => by
        apply Subtype.ext
        apply Subtype.ext
        have h10 : g.1.1 1 0 = 0 := g.2
        have hd : g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0 = 1 := by
          have := g.1.2
          rwa [Matrix.det_fin_two] at this
        rw [h10, mul_zero, sub_zero] at hd
        have h00 : g.1.1 0 0 = 1 := by
          rcases hz2 (g.1.1 0 0) with h0 | h1
          · rw [h0, zero_mul] at hd; exact absurd hd (by decide)
          · exact h1
        have h11 : g.1.1 1 1 = 1 := by
          rw [h00, one_mul] at hd; exact hd
        rcases hz2 (g.1.1 0 1) with hb | hb
        · have hbe : (g.1.1 0 1 == 1) = false := by rw [hb]; decide
          simp only [hbe, Bool.false_eq_true, ↓reduceIte]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h00, hb, h10, h11]
        · have hbe : (g.1.1 0 1 == 1) = true := by rw [hb]; decide
          simp only [hbe, ↓reduceIte]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [g1, m1, h00, hb, h10, h11]
      right_inv := fun b => by
        cases b
        · change ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 == 1) = false; decide
        · change (m1 0 1 == 1) = true; decide
    }
    rw [Nat.card_congr e]
    simp
  have hidx : gamma0Subgroup.index = 3 := by
    have hlag := gamma0Subgroup.card_mul_index
    rw [hcardG0, Nat.card_eq_fintype_card, hcardSL] at hlag
    omega
  have hdim : ∀ k : ℕ, gamma0Dim k = k / 2 + 1 := by
    intro k
    unfold gamma0Dim
    have heq : ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
        (fun p => p.1 + 2 * p.2 = k)).card = (Finset.range (k / 2 + 1)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        exact Prod.ext (by omega) h
      · intro b hb
        simp only [Finset.mem_range] at hb
        refine ⟨(k - 2 * b, b), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
    rw [heq, Finset.card_range]
  refine ⟨⟨hcardSL, hidx⟩, hdim, ?_, by norm_num, ?_⟩
  · simp [hdim]
  · intro t2 t3 t4 h
    exact ⟨by linear_combination h, by linear_combination -t2 ^ 4 * h⟩
