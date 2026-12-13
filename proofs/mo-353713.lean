import OMAStatements.S_mo_353713
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

private noncomputable def colUnit {F : Type} [Field F] {n : ℕ} (k : Fin n) (u : Fin n → F)
    (hk : u k ≠ 0) : Matrix.GeneralLinearGroup (Fin n) F :=
  let A : Matrix (Fin n) (Fin n) F := fun i j => if j = k then u i else if i = j then 1 else 0
  let B : Matrix (Fin n) (Fin n) F := fun i j =>
    if j = k then (if i = k then (u k)⁻¹ else -(u i * (u k)⁻¹)) else if i = j then 1 else 0
  { val := A
    inv := B
    val_inv := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [A, B]
      by_cases hj : j = k
      · subst hj
        by_cases hi : i = j
        · subst hi
          rw [Finset.sum_eq_single i]
          · simp [mul_inv_cancel₀ hk]
          · intro r _ hri; simp [hri, hri.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have himem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro r hr hri
            have hrj : r ≠ j := Finset.ne_of_mem_erase hr
            simp [hrj, hri.symm]
          · intro hni; exact absurd himem hni
      · rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro r _ hrj
          simp [hj, hrj]
        · intro h; exact absurd (Finset.mem_univ j) h
    inv_val := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [A, B]
      by_cases hj : j = k
      · subst hj
        by_cases hi : i = j
        · subst hi
          rw [Finset.sum_eq_single i]
          · simp [inv_mul_cancel₀ hk]
          · intro r _ hri; simp [hri, hri.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have himem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
          rw [Finset.sum_eq_single i]
          · simp only [hi, ↓reduceIte, one_mul, neg_mul]
            rw [mul_assoc, inv_mul_cancel₀ hk, mul_one, neg_add_cancel]
          · intro r hr hri
            have hrj : r ≠ j := Finset.ne_of_mem_erase hr
            simp [hrj, hri.symm]
          · intro hni; exact absurd himem hni
      · rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro r _ hrj
          simp [hj, hrj]
        · intro h; exact absurd (Finset.mem_univ j) h }

private def swapUnit {F : Type} [Field F] {n : ℕ} (a b : Fin n) :
    Matrix.GeneralLinearGroup (Fin n) F :=
  let P : Matrix (Fin n) (Fin n) F := fun i j => if i = Equiv.swap a b j then 1 else 0
  { val := P
    inv := P
    val_inv := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [P]
      rw [Finset.sum_eq_single (Equiv.swap a b j)]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    inv_val := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [P]
      rw [Finset.sum_eq_single (Equiv.swap a b j)]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h }

theorem OMA.solution : type_of% @OMA.S_mo_353713.main := by
  intro F _ n u v hu hv
  have hku : ∃ k : Fin n, u k ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  have hkv : ∃ k : Fin n, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨ku, huku⟩ := hku
  obtain ⟨kv, hvkv⟩ := hkv
  let Mu := colUnit ku u huku
  let Mv := colUnit kv v hvkv
  let P := swapUnit (F := F) ku kv
  refine ⟨Mv * P * Mu⁻¹, ?_⟩
  have hMu : Mu.val.mulVec (Pi.single ku 1) = u := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Mu, colUnit]
    rw [Finset.sum_eq_single ku]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hMv : Mv.val.mulVec (Pi.single kv 1) = v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Mv, colUnit]
    rw [Finset.sum_eq_single kv]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP : P.val.mulVec (Pi.single ku 1) = Pi.single kv 1 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, P, swapUnit]
    rw [Finset.sum_eq_single ku]
    · by_cases h : i = kv
      · subst h; simp
      · simp [h]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinv : Mu⁻¹.val.mulVec u = Pi.single ku 1 := by
    rw [← hMu, Matrix.mulVec_mulVec]
    have h1 : Mu⁻¹.val * Mu.val = 1 := Units.inv_mul Mu
    rw [h1, Matrix.one_mulVec]
  calc (Mv * P * Mu⁻¹).val.mulVec u
      = Mv.val.mulVec (P.val.mulVec (Mu⁻¹.val.mulVec u)) := by
        simp [Matrix.mulVec_mulVec, mul_assoc]
    _ = Mv.val.mulVec (P.val.mulVec (Pi.single ku 1)) := by rw [hinv]
    _ = Mv.val.mulVec (Pi.single kv 1) := by rw [hP]
    _ = v := hMv
