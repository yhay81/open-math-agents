import OMAStatements.S_mo_424904
import Mathlib

open OMA.S_mo_424904

private def swapBlocks (n : ℕ) : Equiv.Perm (Fin (2 * n)) where
  toFun j := if h : j.1 < n then ⟨j.1 + n, by omega⟩ else ⟨j.1 - n, by omega⟩
  invFun j := if h : j.1 < n then ⟨j.1 + n, by omega⟩ else ⟨j.1 - n, by omega⟩
  left_inv j := by
    apply Fin.ext
    by_cases h : j.1 < n
    · simp [h, show ¬ j.1 + n < n by omega]
    · simp [h, show j.1 - n < n by omega]; omega
  right_inv j := by
    apply Fin.ext
    by_cases h : j.1 < n
    · simp [h, show ¬ j.1 + n < n by omega]
    · simp [h, show j.1 - n < n by omega]; omega

private lemma sign_swapBlocks (n : ℕ) :
    Equiv.Perm.sign (swapBlocks n) = (-1 : ℤˣ) ^ n := by
  let σ : Fin n → Equiv.Perm (Fin (2 * n)) := fun k =>
    Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + n, by omega⟩
  have hprod : swapBlocks n = (List.finRange n).foldr (fun k acc => σ k * acc) 1 := by
    have hact : ∀ (l : List (Fin n)) (hl : l.Nodup) (j : Fin (2 * n)),
        (l.foldr (fun k acc => σ k * acc) 1) j =
          if h : j.1 < n then
            if ⟨j.1, h⟩ ∈ l then ⟨j.1 + n, by omega⟩ else j
          else
            if ⟨j.1 - n, by omega⟩ ∈ l then ⟨j.1 - n, by omega⟩ else j := by
      intro l hl j
      induction l with
      | nil => simp
      | cons a rest ih =>
        have ha : a ∉ rest := (List.nodup_cons.mp hl).1
        have hrest : rest.Nodup := (List.nodup_cons.mp hl).2
        simp only [List.foldr_cons, Equiv.Perm.mul_apply, ih hrest]
        by_cases hj : j.1 < n
        · simp only [hj, ↓reduceDIte]
          by_cases hmem : (⟨j.1, hj⟩ : Fin n) ∈ rest
          · rw [if_pos hmem, if_pos (List.mem_cons_of_mem a hmem)]
            have hne1 : (⟨j.1 + n, by omega⟩ : Fin (2 * n)) ≠ ⟨a.1, by omega⟩ := by
              intro h; have hv : j.1 + n = a.1 := congrArg Fin.val h; omega
            have hne2 : (⟨j.1 + n, by omega⟩ : Fin (2 * n)) ≠ ⟨a.1 + n, by omega⟩ := by
              intro h; have hv : j.1 + n = a.1 + n := congrArg Fin.val h
              have hja : (⟨j.1, hj⟩ : Fin n) = a := Fin.ext (by dsimp only; omega)
              exact ha (hja ▸ hmem)
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          · rw [if_neg hmem]
            by_cases hja : (⟨j.1, hj⟩ : Fin n) = a
            · rw [if_pos (List.mem_cons.mpr (Or.inl hja))]
              have hval : j.1 = a.1 := congrArg Fin.val hja
              have heq : j = ⟨a.1, by omega⟩ := Fin.ext hval
              calc σ a j = σ a ⟨a.1, by omega⟩ := congrArg (σ a) heq
                _ = ⟨a.1 + n, by omega⟩ := Equiv.swap_apply_left _ _
                _ = ⟨j.1 + n, by omega⟩ := Fin.ext (by dsimp only; omega)
            · rw [if_neg (by simp [hja, hmem])]
              have hne1 : j ≠ ⟨a.1, by omega⟩ := fun h =>
                hja (Fin.ext (by have hv : j.1 = a.1 := congrArg Fin.val h; exact hv))
              have hne2 : j ≠ ⟨a.1 + n, by omega⟩ := fun h => by
                have hv : j.1 = a.1 + n := congrArg Fin.val h; omega
              exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · simp only [hj, ↓reduceDIte]
          by_cases hmem : (⟨j.1 - n, by omega⟩ : Fin n) ∈ rest
          · rw [if_pos hmem, if_pos (List.mem_cons_of_mem a hmem)]
            have hne1 : (⟨j.1 - n, by omega⟩ : Fin (2 * n)) ≠ ⟨a.1, by omega⟩ := by
              intro h; have hv : j.1 - n = a.1 := congrArg Fin.val h
              have hja : (⟨j.1 - n, by omega⟩ : Fin n) = a := Fin.ext hv
              exact ha (hja ▸ hmem)
            have hne2 : (⟨j.1 - n, by omega⟩ : Fin (2 * n)) ≠ ⟨a.1 + n, by omega⟩ := by
              intro h; have hv : j.1 - n = a.1 + n := congrArg Fin.val h; omega
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          · rw [if_neg hmem]
            by_cases hja : (⟨j.1 - n, by omega⟩ : Fin n) = a
            · rw [if_pos (List.mem_cons.mpr (Or.inl hja))]
              have hval : j.1 - n = a.1 := congrArg Fin.val hja
              have heq : j = ⟨a.1 + n, by omega⟩ := Fin.ext (by dsimp only; omega)
              calc σ a j = σ a ⟨a.1 + n, by omega⟩ := congrArg (σ a) heq
                _ = ⟨a.1, by omega⟩ := Equiv.swap_apply_right _ _
                _ = ⟨j.1 - n, by omega⟩ := Fin.ext (by dsimp only; omega)
            · rw [if_neg (by simp [hja, hmem])]
              have hne1 : j ≠ ⟨a.1, by omega⟩ := fun h => by
                have hv : j.1 = a.1 := congrArg Fin.val h; omega
              have hne2 : j ≠ ⟨a.1 + n, by omega⟩ := fun h =>
                hja (Fin.ext (by have hv : j.1 = a.1 + n := congrArg Fin.val h; dsimp only; omega))
              exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    ext j
    rw [hact (List.finRange n) (List.nodup_finRange n) j]
    simp [swapBlocks, List.mem_finRange]
  rw [hprod]
  have hsign : ∀ l : List (Fin n),
      Equiv.Perm.sign (l.foldr (fun k acc => σ k * acc) 1) = (-1 : ℤˣ) ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldr_cons, map_mul, ih, List.length_cons, pow_succ']
      have hne : (⟨a.1, by omega⟩ : Fin (2 * n)) ≠ ⟨a.1 + n, by omega⟩ := by
        intro h; have hv : a.1 = a.1 + n := congrArg Fin.val h; omega
      simp [σ, Equiv.Perm.sign_swap hne]
  rw [hsign, List.length_finRange]

theorem OMA.solution : type_of% @OMA.S_mo_424904.main := by
  have hgen : ∀ (n : ℕ) (Z : Matrix (Fin (2 * n)) (Fin n) ℂ),
      star (pairConjGen n Z).det = (-1 : ℂ) ^ n * (pairConjGen n Z).det := by
    intro n Z
    have hconj_eq : (pairConjGen n Z).map star =
        (pairConjGen n Z).submatrix id (swapBlocks n) := by
      apply Matrix.ext; intro i j
      simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, pairConjGen, Matrix.of_apply,
        swapBlocks, Equiv.coe_fn_mk]
      by_cases h : j.1 < n
      · simp [h, show ¬ j.1 + n < n by omega]
      · simp [h, show j.1 - n < n by omega]
    calc star (pairConjGen n Z).det
        = ((pairConjGen n Z).map star).det := by
            change (starRingEnd ℂ) (pairConjGen n Z).det =
              ((starRingEnd ℂ).mapMatrix (pairConjGen n Z)).det
            exact RingHom.map_det (starRingEnd ℂ) (pairConjGen n Z)
      _ = ((pairConjGen n Z).submatrix id (swapBlocks n)).det := by rw [hconj_eq]
      _ = (Equiv.Perm.sign (swapBlocks n) : ℤ) * (pairConjGen n Z).det := by
            rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
              Matrix.det_transpose]
      _ = (-1 : ℂ) ^ n * (pairConjGen n Z).det := by
            rw [sign_swapBlocks]; simp
  refine ⟨hgen, ?_, ?_, ?_⟩
  · intro Z
    have heq : pairConj Z = pairConjGen 2 Z := rfl
    rw [heq]
    have h := hgen 2 Z
    have h2 : (-1 : ℂ) ^ 2 = 1 := by norm_num
    rw [h2, one_mul] at h
    have him := congrArg Complex.im h
    change -(pairConjGen 2 Z).det.im = (pairConjGen 2 Z).det.im at him
    linarith
  · intro g Z
    have hmul : pairConj (g.map Complex.ofReal * Z) = g.map Complex.ofReal * pairConj Z := by
      apply Matrix.ext; intro i j
      simp only [pairConj, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
      by_cases h : j.1 < 2
      · simp [h]
      · simp only [h, ↓reduceDIte, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
    rw [hmul, Matrix.det_mul,
      show g.map Complex.ofReal = Complex.ofRealHom.mapMatrix g from rfl,
      ← RingHom.map_det Complex.ofRealHom g]
    simp [Complex.mul_re]
  · intro t
    have hpc : pairConj (familyZ t) =
        !![(1 : ℂ), 0, 1, 0;
           0, 1, 0, 1;
           Complex.I, 0, -Complex.I, 0;
           0, (t : ℂ) * Complex.I, 0, -((t : ℂ) * Complex.I)] := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [pairConj, familyZ]
    have hdet : (pairConj (familyZ t)).det = (-4 * t : ℂ) := by
      rw [hpc, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
      linear_combination (4 * (t : ℂ)) * Complex.I_sq
    rw [hdet]
    simp
