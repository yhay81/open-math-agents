import OMAStatements.S_mo_454344

open OMA.S_mo_454344

theorem OMA.solution : type_of% @OMA.S_mo_454344.main := by
  intro R I X _ _ _ _ _ f
  let φ : X × X →ₗ[R] X × (X ⧸ LinearMap.range f) :=
    { toFun := fun p => (p.1 + p.2, (LinearMap.range f).mkQ p.2)
      map_add' := fun p q => by
        ext
        · exact add_add_add_comm p.1 q.1 p.2 q.2
        · exact map_add (LinearMap.range f).mkQ p.2 q.2
      map_smul' := fun r p => by
        ext
        · exact (smul_add r p.1 p.2).symm
        · exact map_smul (LinearMap.range f).mkQ r p.2 }
  have hsurj : Function.Surjective φ := by
    rintro ⟨u, q⟩
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range f) q
    refine ⟨(u - v, v), ?_⟩
    ext
    · exact sub_add_cancel u v
    · rfl
  have hker : LinearMap.ker φ = pushoutRel R I X f := by
    ext ⟨x₁, x₂⟩
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, pushoutRel]
    constructor
    · rintro ⟨hadd, ⟨a, ha⟩⟩
      refine ⟨-a, ?_⟩
      ext
      · show f (-a) = x₁
        rw [map_neg, ha]
        exact (eq_neg_of_add_eq_zero_left hadd).symm
      · show -(f (-a)) = x₂
        rw [map_neg, neg_neg, ha]
    · rintro ⟨a, ha⟩
      have h1 : f a = x₁ := congrArg Prod.fst ha
      have h2 : -(f a) = x₂ := congrArg Prod.snd ha
      refine ⟨?_, ⟨-a, ?_⟩⟩
      · rw [← h1, ← h2, add_neg_cancel]
      · rw [map_neg, h2]
  let g : ((X × X) ⧸ pushoutRel R I X f) →ₗ[R] (X × (X ⧸ LinearMap.range f)) :=
    (pushoutRel R I X f).liftQ φ (le_of_eq hker.symm)
  have hinj : Function.Injective g := by
    intro q₁ q₂ h
    obtain ⟨p₁, rfl⟩ := Submodule.mkQ_surjective (pushoutRel R I X f) q₁
    obtain ⟨p₂, rfl⟩ := Submodule.mkQ_surjective (pushoutRel R I X f) q₂
    change φ p₁ = φ p₂ at h
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← hker,
      LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact h
  have hsurj_g : Function.Surjective g := by
    intro y
    obtain ⟨p, rfl⟩ := hsurj y
    exact ⟨(pushoutRel R I X f).mkQ p, rfl⟩
  refine ⟨LinearEquiv.ofBijective g ⟨hinj, hsurj_g⟩, ?_⟩
  intro x₁ x₂
  rfl
