import OMAStatements.S_mo_50553
import Mathlib

open OMA.S_mo_50553

theorem OMA.solution : type_of% @OMA.S_mo_50553.main := by
  intro e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [kahlerCone, intPair, fiberClass, negCurve, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro x ⟨h1, h2⟩
    unfold selfInt intPair
    have : 0 < 2 * x.2 - (e : ℝ) * x.1 := by nlinarith [Nat.cast_nonneg (α := ℝ) e]
    nlinarith
  · rintro x ⟨h1, h2⟩ p q hp hq hpq
    unfold intPair
    rcases hpq with hp0 | hq0
    · have hp_pos : 0 < p := lt_of_le_of_ne hp hp0.symm
      nlinarith
    · have hq_pos : 0 < q := lt_of_le_of_ne hq hq0.symm
      nlinarith
  · rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ t ht0 ht1
    simp only [kahlerCone, Set.mem_ofPred_eq]
    constructor
    · rcases eq_or_lt_of_le ht0 with rfl | hpos
      · linarith
      · nlinarith
    · rcases eq_or_lt_of_le ht0 with rfl | hpos
      · linarith
      · have h1 : t * ((e : ℝ) * x.1) < t * x.2 := mul_lt_mul_of_pos_left hx2 hpos
        have h2 : (1 - t) * ((e : ℝ) * y.1) ≤ (1 - t) * y.2 :=
          mul_le_mul_of_nonneg_left (le_of_lt hy2) (by linarith)
        linarith
  · rintro x ⟨hx1, _⟩ ⟨hnx1, _⟩
    linarith
  · simp [kahlerCone, fiberClass]
  · simp only [kahlerCone, c1Class, Set.mem_ofPred_eq]
    constructor
    · intro ⟨_, h⟩
      have hcast : (e : ℝ) < 2 := by linarith
      have he : e < 2 := by exact_mod_cast hcast
      omega
    · rintro (rfl | rfl) <;> norm_num
