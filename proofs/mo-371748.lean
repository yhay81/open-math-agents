import OMAStatements.S_mo_371748

/-!
Proof of `OMA.S_mo_371748.main` (MathOverflow 371748).
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_371748.main := by
  constructor
  · intro k G V _ _ _ _
    exact ⟨MonoidAlgebra.lift k (V →ₗ[k] V) G⟩
  · intro k G V W _ _ _ _ _ _ ρV ρW f
    constructor
    · intro hG a
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        simpa [MonoidAlgebra.lift_of] using hG g
      | add a b ha hb =>
        simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
      | smul c a ha =>
        simp only [map_smul, LinearMap.comp_smul, LinearMap.smul_comp, ha]
    · intro hA g
      simpa [MonoidAlgebra.lift_of] using hA (MonoidAlgebra.of k G g)
