import OMAStatements.S_mo_272292
import Mathlib

namespace OMA.P_mo_272292

open OMA.S_mo_272292

end OMA.P_mo_272292

open OMA.P_mo_272292 OMA.S_mo_272292 in
theorem OMA.solution : type_of% @OMA.S_mo_272292.main := by
  intro m g n u v w r c₀ c₁ c₂ c
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, fun h => ⟨by unfold moduliDimC; omega, by unfold moduliDimC; omega⟩,
    ⟨by decide, by decide, by decide, by decide⟩⟩
  · unfold wpSymp
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · unfold wpSymp
    exact Finset.sum_eq_zero fun i _ => by ring
  · unfold wpSymp
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · unfold wpSymp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
  · constructor
    · intro h
      apply Prod.ext <;> funext i
      · have := h (0, Pi.single i 1)
        unfold wpSymp at this
        rw [Finset.sum_eq_single i] at this
        · simpa using this
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have := h (Pi.single i 1, 0)
        unfold wpSymp at this
        rw [Finset.sum_eq_single i] at this
        · simpa using this
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    · rintro rfl v'; simp [wpSymp]
  · unfold wpSymp fnTwist
    exact Finset.sum_congr rfl fun i _ => by dsimp only; ring
  · have h00 : shearMat c₀ 0 0 = 1 := rfl
    have h01 : shearMat c₀ 0 1 = 0 := rfl
    have h10 : shearMat c₀ 1 0 = c₀ := rfl
    have h11 : shearMat c₀ 1 1 = 1 := rfl
    rw [Matrix.det_fin_two, h00, h01, h10, h11]; ring
  · have sh00 : ∀ x, shearMat x 0 0 = 1 := fun _ => rfl
    have sh01 : ∀ x, shearMat x 0 1 = 0 := fun _ => rfl
    have sh10 : ∀ x, shearMat x 1 0 = x := fun _ => rfl
    have sh11 : ∀ x, shearMat x 1 1 = 1 := fun _ => rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp only [Fin.zero_eta, Fin.mk_one, sh00, sh01, sh10, sh11] <;>
      ring
