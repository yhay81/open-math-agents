import OMAStatements.S_mo_219124
import Mathlib

open OMA.S_mo_219124

theorem OMA.solution : type_of% @OMA.S_mo_219124.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E T M x y k
    refine ⟨?_, ?_, ?_⟩
    · intro e; simp
    · intro hx hy e
      have h : (∑ t : Fin T, ∑ j : Fin 7, M e t j * ((x + y) t j : ℤ)) =
          (∑ t : Fin T, ∑ j : Fin 7, M e t j * (x t j : ℤ)) +
          (∑ t : Fin T, ∑ j : Fin 7, M e t j * (y t j : ℤ)) := by
        simp_rw [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      rw [h, hx e, hy e, add_zero]
    · intro hx e
      have h : (∑ t : Fin T, ∑ j : Fin 7, M e t j * ((k • x) t j : ℤ)) =
          (k : ℤ) * ∑ t : Fin T, ∑ j : Fin 7, M e t j * (x t j : ℤ) := by
        simp_rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h, hx e, mul_zero]
  · intro T x y k
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hx t
        rcases hx t with ⟨h45, h46, h56⟩
        exact ⟨mul_eq_zero.mpr h45, mul_eq_zero.mpr h46, mul_eq_zero.mpr h56⟩
      · intro hx t
        rcases hx t with ⟨h45, h46, h56⟩
        exact ⟨mul_eq_zero.mp h45, mul_eq_zero.mp h46, mul_eq_zero.mp h56⟩
    · intro hx t
      rcases hx t with ⟨h45, h46, h56⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases h45 with h | h <;> [left; right] <;> simp [h]
      · rcases h46 with h | h <;> [left; right] <;> simp [h]
      · rcases h56 with h | h <;> [left; right] <;> simp [h]
    · intro hx hy
      constructor
      · intro hxy t
        rcases hxy t with ⟨h45, h46, h56⟩
        simp only [Pi.add_apply, Nat.add_eq_zero_iff] at h45 h46 h56
        exact ⟨h45.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2),
               h46.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2),
               h45.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1),
               h56.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2),
               h46.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1),
               h56.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩
      · intro hcross t
        rcases hx t with ⟨hx45, hx46, hx56⟩
        rcases hy t with ⟨hy45, hy46, hy56⟩
        rcases hcross t with ⟨c45, c46, c54, c56, c64, c65⟩
        refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Nat.add_eq_zero_iff]
        · rcases hx45 with h1 | h1 <;> rcases hy45 with h2 | h2
          · exact Or.inl ⟨h1, h2⟩
          · exact c54.elim (fun h => Or.inr ⟨h, h2⟩) (fun h => Or.inl ⟨h1, h⟩)
          · exact c45.elim (fun h => Or.inl ⟨h, h2⟩) (fun h => Or.inr ⟨h1, h⟩)
          · exact Or.inr ⟨h1, h2⟩
        · rcases hx46 with h1 | h1 <;> rcases hy46 with h2 | h2
          · exact Or.inl ⟨h1, h2⟩
          · exact c64.elim (fun h => Or.inr ⟨h, h2⟩) (fun h => Or.inl ⟨h1, h⟩)
          · exact c46.elim (fun h => Or.inl ⟨h, h2⟩) (fun h => Or.inr ⟨h1, h⟩)
          · exact Or.inr ⟨h1, h2⟩
        · rcases hx56 with h1 | h1 <;> rcases hy56 with h2 | h2
          · exact Or.inl ⟨h1, h2⟩
          · exact c65.elim (fun h => Or.inr ⟨h, h2⟩) (fun h => Or.inl ⟨h1, h⟩)
          · exact c56.elim (fun h => Or.inl ⟨h, h2⟩) (fun h => Or.inr ⟨h1, h⟩)
          · exact Or.inr ⟨h1, h2⟩
  · intro T F h
    exact ⟨by omega, ⟨T, by omega⟩⟩
  · intro T w x y k
    have hadd : eulerW w (x + y) = eulerW w x + eulerW w y := by
      unfold eulerW
      simp_rw [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    have hsmul : eulerW w (k • x) = (k : ℤ) * eulerW w x := by
      unfold eulerW
      simp_rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring
    exact ⟨hadd, hsmul, fun hx hy => by omega, fun hx hy => by omega⟩
