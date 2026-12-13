import OMAStatements.S_mo_212081

-- Problem: Abelian group object structure on TrivSqZeroExt R M in CommRing/R (MathOverflow 212081)
-- Upstream: statements/mo-212081.lean (declaration OMA.S_mo_212081.main)
-- Credit: @yhay81

open OMA.S_mo_212081 in
theorem OMA.solution : type_of% @OMA.S_mo_212081.main := by
  intro R M _ _ _ _ _
  let addHom : fiberProd R M →+* TrivSqZeroExt R M :=
    { toFun := fun p =>
        TrivSqZeroExt.inl (TrivSqZeroExt.fst p.1.1) +
        TrivSqZeroExt.inr (TrivSqZeroExt.snd p.1.1 + TrivSqZeroExt.snd p.1.2)
      map_one' := by
        apply TrivSqZeroExt.ext <;> simp
      map_mul' := fun p q => by
        have hp : TrivSqZeroExt.fst p.1.1 = TrivSqZeroExt.fst p.1.2 := p.2
        have hq : TrivSqZeroExt.fst q.1.1 = TrivSqZeroExt.fst q.1.2 := q.2
        apply TrivSqZeroExt.ext
        · simp
        · simp only [Subring.coe_mul, Prod.fst_mul, Prod.snd_mul,
            TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, zero_add, add_zero, hp, hq]
          simp only [smul_add, op_smul_eq_smul]
          abel
      map_zero' := by
        apply TrivSqZeroExt.ext <;> simp
      map_add' := fun p q => by
        apply TrivSqZeroExt.ext
        · simp
        · simp only [Subring.coe_add, Prod.fst_add, Prod.snd_add,
            TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
          abel }
  let negHom : TrivSqZeroExt R M →+* TrivSqZeroExt R M :=
    { toFun := fun x =>
        TrivSqZeroExt.inl (TrivSqZeroExt.fst x) + TrivSqZeroExt.inr (-TrivSqZeroExt.snd x)
      map_one' := by
        apply TrivSqZeroExt.ext <;> simp
      map_mul' := fun x y => by
        apply TrivSqZeroExt.ext
        · simp
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, zero_add, add_zero, op_smul_eq_smul, smul_neg]
          abel
      map_zero' := by
        apply TrivSqZeroExt.ext <;> simp
      map_add' := fun x y => by
        apply TrivSqZeroExt.ext
        · simp
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
          abel }
  refine ⟨addHom, negHom, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    constructor <;> simp [addHom]
  · intro x
    constructor <;> simp [negHom]
  · intro x
    apply TrivSqZeroExt.ext <;> simp [addHom]
  · intro x h
    apply TrivSqZeroExt.ext <;> simp [addHom, negHom]
  · intro x y h
    apply TrivSqZeroExt.ext
    · simp [addHom, h]
    · simp [addHom, add_comm]
