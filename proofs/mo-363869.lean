import OMAStatements.S_mo_363869

namespace OMA.P_mo_363869

open OMA.S_mo_363869

theorem ncard4 (x : Fin 4 → ℝ) : (Function.support x).ncard =
    (if x 0 ≠ 0 then 1 else 0) + (if x 1 ≠ 0 then 1 else 0) +
      (if x 2 ≠ 0 then 1 else 0) + (if x 3 ≠ 0 then 1 else 0) := by
  classical
  have : Function.support x = ((Finset.univ.filter fun i => x i ≠ 0 : Finset (Fin 4)) : Set (Fin 4)) := by
    ext i
    simp
  rw [this, Set.ncard_coe_finset, Finset.card_filter, Fin.sum_univ_four]

theorem sparse2 (x : Fin 4 → ℝ) (h : (if x 0 ≠ 0 then 1 else 0) + (if x 1 ≠ 0 then 1 else 0) +
      (if x 2 ≠ 0 then 1 else 0) + (if x 3 ≠ 0 then 1 else 0) = 2) : ExactlySparse 2 x := by
  unfold ExactlySparse
  rw [ncard4]
  exact h

noncomputable def A : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0]

theorem hA0 (x : Fin 4 → ℝ) : A.mulVec x 0 = x 0 := by
  simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem hA1 (x : Fin 4 → ℝ) : A.mulVec x 1 = x 1 := by
  simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

open Classical in
noncomputable def decode (y : Fin 2 → ℝ) (i : Fin 4) : Fin 2 :=
  if i = 0 then 0 else if i = 1 then (if y 0 ≠ 0 then 1 else 0)
  else if i = 2 then (if y 0 ≠ 0 ∨ y 1 ≠ 0 then 1 else 0) else 1

set_option maxHeartbeats 4000000 in
theorem partition : AllowsPartition 2 A := by
  refine ⟨decode, fun x hx c => ?_⟩
  unfold ExactlySparse at hx
  rw [ncard4] at hx
  have e : ∀ i, decode (A.mulVec x) i = decode ![x 0, x 1] i := by
    intro i
    unfold decode
    rw [hA0, hA1]
    rfl
  simp only [e]
  by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> by_cases h2 : x 2 = 0 <;>
    by_cases h3 : x 3 = 0 <;> simp [h0, h1, h2, h3] at hx <;> fin_cases c
  all_goals first
    | (refine ⟨0, ?_, ?_⟩ <;> [simp [decode, h0, h1, h2, h3];
        (intro j hj; fin_cases j <;> simp_all [decode])]; done)
    | (refine ⟨1, ?_, ?_⟩ <;> [simp [decode, h0, h1, h2, h3];
        (intro j hj; fin_cases j <;> simp_all [decode])]; done)
    | (refine ⟨2, ?_, ?_⟩ <;> [simp [decode, h0, h1, h2, h3];
        (intro j hj; fin_cases j <;> simp_all [decode])]; done)
    | (refine ⟨3, ?_, ?_⟩ <;> [simp [decode, h0, h1, h2, h3];
        (intro j hj; fin_cases j <;> simp_all [decode])]; done)

theorem kernel (r : ℕ) (hr : r ≤ 2) (B : Matrix (Fin r) (Fin 4) ℝ) :
    ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ v 3 = 0 ∧ B.mulVec v = 0 := by
  let B' : Matrix (Fin r) (Fin 3) ℝ := fun i j => B i (Fin.castSucc j)
  have hk : LinearMap.ker (Matrix.mulVecLin B') ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hk
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
  refine ⟨![u 0, u 1, u 2, 0], ?_, rfl, ?_⟩
  · intro h
    apply hu0
    funext j
    have h' := congrFun h
    fin_cases j
    · simpa using h' 0
    · simpa using h' 1
    · simpa using h' 2
  · funext i
    have := congrFun hu i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, B',
      Pi.zero_apply] at this ⊢
    simpa using this

theorem norecover (r : ℕ) (hr : r ≤ 2) (B : Matrix (Fin r) (Fin 4) ℝ) :
    ¬ AllowsRecovery 2 B := by
  intro hB
  obtain ⟨v, hv, hv3, hBv⟩ := kernel r hr B
  have key : ∀ y : Fin 4 → ℝ, ExactlySparse 2 y → ExactlySparse 2 (y + v) → False := by
    intro y hy hyv
    have := hB hyv hy (by rw [Matrix.mulVec_add, hBv, add_zero])
    apply hv
    have h2 := congrArg (fun z => z - y) this
    simpa using h2
  have hpos : ∀ a : ℝ, 0 < |a| + 1 := fun a => by positivity
  by_cases h0 : v 0 = 0 <;> by_cases h1 : v 1 = 0 <;> by_cases h2 : v 2 = 0
  · apply hv
    funext j
    fin_cases j <;> simp [h0, h1, h2, hv3]
  · -- support {2}
    have ht : |v 2| + 1 + v 2 ≠ 0 := by
      have := neg_abs_le (v 2); linarith [hpos (v 2)]
    refine key ![0, 0, |v 2| + 1, 1] (sparse2 _ ?_) (sparse2 _ ?_)
    · have := (hpos (v 2)).ne'; simp [this]
    · simp [h0, h1, hv3, ht]
  · -- support {1}
    have ht : |v 1| + 1 + v 1 ≠ 0 := by
      have := neg_abs_le (v 1); linarith [hpos (v 1)]
    refine key ![0, |v 1| + 1, 0, 1] (sparse2 _ ?_) (sparse2 _ ?_)
    · have := (hpos (v 1)).ne'; simp [this]
    · simp [h0, h2, hv3, ht]
  · -- support {1,2}
    refine key ![0, 0, -v 2, 1] (sparse2 _ ?_) (sparse2 _ ?_)
    · simp [h2]
    · simp [h0, h1, h2, hv3]
  · -- support {0}
    have ht : |v 0| + 1 + v 0 ≠ 0 := by
      have := neg_abs_le (v 0); linarith [hpos (v 0)]
    refine key ![|v 0| + 1, 0, 0, 1] (sparse2 _ ?_) (sparse2 _ ?_)
    · have := (hpos (v 0)).ne'; simp [this]
    · simp [h1, h2, hv3, ht]
  · -- support {0,2}
    refine key ![0, 0, -v 2, 1] (sparse2 _ ?_) (sparse2 _ ?_)
    · simp [h2]
    · simp [h0, h1, h2, hv3]
  · -- support {0,1}
    refine key ![0, -v 1, 0, 1] (sparse2 _ ?_) (sparse2 _ ?_)
    · simp [h1]
    · simp [h0, h1, h2, hv3]
  · -- support {0,1,2}
    have ht : |v 1| + 1 + v 1 ≠ 0 := by
      have := neg_abs_le (v 1); linarith [hpos (v 1)]
    refine key ![0, |v 1| + 1, -v 2, 0] (sparse2 _ ?_) (sparse2 _ ?_)
    · have := (hpos (v 1)).ne'; simp [this, h2]
    · simp [h0, h2, hv3, ht]

end OMA.P_mo_363869

open OMA.P_mo_363869 in
theorem OMA.solution : type_of% @OMA.S_mo_363869.main :=
  ⟨2, 4, 2, le_rfl, le_rfl, by norm_num, ⟨A, partition⟩, fun r hr B => norecover r hr B⟩
