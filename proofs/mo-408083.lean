import OMAStatements.S_mo_408083

/-!
Proof of `OMA.S_mo_408083.main` (MathOverflow 408083).
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_408083.main := by
  intro R L _ _ _ B hsym hinv
  dsimp only
  have h12 : ∀ x y z : L, B ⁅y, x⁆ z = -B ⁅x, y⁆ z := fun x y z => by
    rw [← lie_skew x y, map_neg, LinearMap.neg_apply, neg_neg]
  have hcyc : ∀ x y z : L, B ⁅x, y⁆ z = B ⁅y, z⁆ x := fun x y z => by
    rw [hinv, hsym]
  have h23 : ∀ x y z : L, B ⁅x, z⁆ y = -B ⁅x, y⁆ z := fun x y z => by
    rw [hcyc x z y, h12 y z x, ← hcyc x y z]
  have h13 : ∀ x y z : L, B ⁅z, y⁆ x = -B ⁅x, y⁆ z := fun x y z => by
    rw [h12 y z x, ← hcyc x y z]
  refine ⟨fun x y z => ⟨h12 x y z, h23 x y z, h13 x y z, hcyc x y z, (hcyc z x y).symm⟩,
    fun x y => ?_, fun x y z w => ?_⟩
  · refine ⟨by simp, ?_, ?_⟩
    · rw [hinv, lie_self, map_zero]
    · rw [hcyc, hinv, lie_self, map_zero]
  · have hj : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      have h := lie_jacobi x y z
      rw [← lie_skew z ⁅x, y⁆, ← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅z, x⁆] at h
      calc ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆
          = -(-⁅⁅x, y⁆, z⁆ + -⁅⁅y, z⁆, x⁆ + -⁅⁅z, x⁆, y⁆) := by abel
        _ = -(0 : L) := by rw [← h]; abel
        _ = 0 := neg_zero
    calc B ⁅⁅x, y⁆, z⁆ w + B ⁅⁅y, z⁆, x⁆ w + B ⁅⁅z, x⁆, y⁆ w
        = B (⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆) w := by simp
      _ = B 0 w := by rw [hj]
      _ = 0 := by simp
