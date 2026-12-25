import OMAStatements.S_mo_349109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_349109.main := by
  constructor
  · intro C A P J pol hinj c₁ c₂ hne hJ
    exact ⟨hJ, fun hp ↦ hne (hinj hp)⟩
  · dsimp only
    let Q₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 2]]
    let Q₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, 4]]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Q₁, Q₂, Matrix.det_fin_two]
    · intro v
      have hv : dotProduct v (Q₁.mulVec v) = 2 * (v 0) ^ 2 + 2 * (v 1) ^ 2 := by
        simp [Q₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hv]
      constructor
      · intro hp h0; subst h0; simp at hp
      · intro hne
        by_contra hle
        push Not at hle
        have h0 : v 0 = 0 := by nlinarith
        have h1 : v 1 = 0 := by nlinarith
        apply hne; funext i; fin_cases i <;> assumption
    · intro v
      have hv : dotProduct v (Q₂.mulVec v) = (v 0) ^ 2 + 4 * (v 1) ^ 2 := by
        simp [Q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hv]
      constructor
      · intro hp h0; subst h0; simp at hp
      · intro hne
        by_contra hle
        push Not at hle
        have h0 : v 0 = 0 := by nlinarith
        have h1 : v 1 = 0 := by nlinarith
        apply hne; funext i; fin_cases i <;> assumption
    · rintro ⟨U, hU⟩
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hU
      change (U.val.transpose * Q₁ * U.val) 0 0 = Q₂ 0 0 at h00
      have hlhs : (U.val.transpose * Q₁ * U.val) 0 0 =
          2 * ((U.val 0 0) ^ 2 + (U.val 1 0) ^ 2) := by
        simp [Matrix.mul_apply, Matrix.transpose_apply, Q₁, Fin.sum_univ_two]; ring
      have hrhs : Q₂ 0 0 = 1 := rfl
      rw [hlhs, hrhs] at h00
      omega
