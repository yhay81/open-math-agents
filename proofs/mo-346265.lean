import OMAStatements.S_mo_346265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346265.main := by
  intro X _ k _ φ
  classical
  have hsum : ∑ x : X, φ (Pi.single x 1) = 1 := by
    rw [← map_sum]
    have h1 : (∑ x : X, (Pi.single x (1 : k) : X → k)) = 1 := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, map_one]
  have hidem : ∀ x : X, φ (Pi.single x 1) = 0 ∨ φ (Pi.single x 1) = 1 := by
    intro x
    have hmul : φ (Pi.single x 1) * φ (Pi.single x 1) = φ (Pi.single x 1) := by
      rw [← map_mul]
      congr 1
      funext y
      by_cases hy : y = x <;> simp [Pi.single_apply, hy]
    have hfac : φ (Pi.single x 1) * (φ (Pi.single x 1) - 1) = 0 := by linear_combination hmul
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have horth : ∀ x y : X, x ≠ y → φ (Pi.single x 1) * φ (Pi.single y 1) = 0 := by
    intro x y hxy
    rw [← map_mul]
    have hz : (Pi.single x (1 : k) : X → k) * Pi.single y 1 = 0 := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp [Pi.single_apply, hxy]
      · simp [Pi.single_apply, hzx]
    rw [hz, map_zero]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, φ (Pi.single x₀ 1) = 1 := by
    by_contra hall
    push_neg at hall
    have h0 : ∑ x : X, φ (Pi.single x 1) = 0 :=
      Finset.sum_eq_zero fun x _ => (hidem x).resolve_right (hall x)
    rw [h0] at hsum
    exact zero_ne_one hsum
  have hother : ∀ y : X, y ≠ x₀ → φ (Pi.single y 1) = 0 := by
    intro y hy
    have h := horth x₀ y hy.symm
    rw [hx₀, one_mul] at h
    exact h
  refine ⟨x₀, fun f => ?_, fun y hy => ?_⟩
  · have hf : f = ∑ x : X, f x • (Pi.single x (1 : k) : X → k) := by
      funext z
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hf]
    rw [map_sum]
    calc
      ∑ x : X, φ (f x • Pi.single x 1) = ∑ x : X, f x * φ (Pi.single x 1) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [AlgHom.map_smul_of_tower, smul_eq_mul]
      _ = f x₀ * φ (Pi.single x₀ 1) := by
        refine Finset.sum_eq_single x₀ (fun y _ hy => by simp [hother y hy]) (by simp)
      _ = f x₀ := by rw [hx₀, mul_one]
  · by_contra hne
    have := hy (Pi.single x₀ 1)
    rw [hx₀, Pi.single_eq_of_ne hne] at this
    exact one_ne_zero this
