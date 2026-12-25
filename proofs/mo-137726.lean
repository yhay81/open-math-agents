import OMAStatements.S_mo_137726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_137726.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y X G _ _ _ q v
    refine ⟨{
      toFun := fun y ↦
        { toFun := fun x ↦ Multiplicative.toAdd (v (Additive.toMul (q y x)))
          map_zero' := by simp
          map_add' := fun x1 x2 ↦ by
            have h1 : q y (x1 + x2) = q y x1 + q y x2 := map_add (q y) x1 x2
            rw [h1]
            change Multiplicative.toAdd (v (Additive.toMul (q y x1) *
              Additive.toMul (q y x2))) = _
            rw [map_mul]; rfl }
      map_zero' := by ext x; simp
      map_add' := fun y1 y2 ↦ by
        ext x
        change Multiplicative.toAdd (v (Additive.toMul (q (y1 + y2) x))) =
          Multiplicative.toAdd (v (Additive.toMul (q y1 x))) +
          Multiplicative.toAdd (v (Additive.toMul (q y2 x)))
        have h1 : q (y1 + y2) x = q y1 x + q y2 x := by rw [map_add]; rfl
        rw [h1]
        change Multiplicative.toAdd (v (Additive.toMul (q y1 x) *
          Additive.toMul (q y2 x))) = _
        rw [map_mul]; rfl }, fun _ _ ↦ rfl⟩
  · intro Y X G _ _ _ q
    exact ⟨⟨MonoidHom.range q, fun f ↦ by simp [MonoidHom.mem_range, eq_comm]⟩,
      fun x ↦ ⟨fun h y ↦ h (q y) ⟨y, rfl⟩, fun h f ⟨y, hy⟩ ↦ hy ▸ h y⟩⟩
  · intro g S hpos hdet
    have hdetQ : ((S.map (Int.castRingHom ℚ)).det) = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_zero]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
    have hden_pos : 0 < ∏ i : Fin g, (v i).den :=
      Finset.prod_pos fun i _ ↦ (v i).pos
    let D : ℤ := (∏ i : Fin g, (v i).den : ℕ)
    let u : Fin g → ℤ := fun i ↦ (v i).num * (D / (v i).den)
    have hu_cast : ∀ i : Fin g, (u i : ℚ) = (D : ℚ) * v i := by
      intro i
      have hdvd : (v i).den ∣ ∏ j : Fin g, (v j).den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden_ne : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).pos.ne'
      have hD_eq : (D : ℚ) = ((v i).den : ℚ) * (((D / (v i).den : ℤ) : ℚ)) := by
        have hnat : ∏ j : Fin g, (v j).den = (v i).den * ((∏ j : Fin g, (v j).den) / (v i).den) :=
          (Nat.mul_div_cancel' hdvd).symm
        have hdiv : (D / (v i).den : ℤ) = (((∏ j : Fin g, (v j).den) / (v i).den : ℕ) : ℤ) := by
          change (((∏ j : Fin g, (v j).den : ℕ) : ℤ) / (((v i).den : ℕ) : ℤ)) = _
          exact (Int.natCast_ediv (∏ j : Fin g, (v j).den) (v i).den).symm
        rw [hdiv]
        change (((∏ j : Fin g, (v j).den : ℕ) : ℤ) : ℚ) = _
        exact_mod_cast hnat
      have hv_eq : v i = (v i).num / ((v i).den : ℚ) := (Rat.num_div_den (v i)).symm
      calc (u i : ℚ)
          = ((v i).num : ℚ) * ((D / (v i).den : ℤ) : ℚ) := by push_cast [u]; rfl
        _ = ((D : ℚ) / ((v i).den : ℚ)) * ((v i).num : ℚ) := by
            rw [hD_eq, mul_div_cancel_left₀ _ hden_ne, mul_comm]
        _ = (D : ℚ) * ((v i).num / ((v i).den : ℚ)) := by ring
        _ = (D : ℚ) * v i := by rw [← hv_eq]
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hv_ne
      funext i
      have hD_ne : (D : ℚ) ≠ 0 := by change (((∏ j : Fin g, (v j).den : ℕ) : ℤ) : ℚ) ≠ 0; exact_mod_cast hden_pos.ne'
      have h0 : (D : ℚ) * v i = 0 := by rw [← hu_cast i, congrFun hu0 i]; simp
      exact (mul_eq_zero.mp h0).resolve_left hD_ne
    have hSu : S.mulVec u = 0 := by
      funext i
      have hc : ((S.mulVec u i : ℤ) : ℚ) = 0 := by
        have hl : ((S.mulVec u i : ℤ) : ℚ) =
            (D : ℚ) * ((S.map (Int.castRingHom ℚ)).mulVec v i) := by
          simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
            Matrix.map_apply, Int.coe_castRingHom, hu_cast, Finset.mul_sum]
          congr 1; ext j; ring
        rw [hl, congrFun hv0 i]; simp
      exact_mod_cast hc
    have hlt := hpos u hu_ne
    rw [hSu, dotProduct_zero] at hlt
    exact lt_irrefl 0 hlt
