import OMAStatements.S_mo_333186

open OMA.S_mo_333186

theorem OMA.solution : type_of% @OMA.S_mo_333186.main := by
  intro K E _ _ _ α e₀ he₀
  have hne : ∀ w : LinearMap.ker α, e₀ + w.1 ≠ 0 := by
    intro w h0
    have hα : α (e₀ + w.1) = 0 := by rw [h0, map_zero]
    rw [map_add, he₀, w.2, add_zero] at hα
    exact one_ne_zero hα
  have hrep_eq : ∀ w : LinearMap.ker α,
      ∃ c : Kˣ, (c : K) • (e₀ + w.1) = (Projectivization.mk K (e₀ + w.1) (hne w)).rep ∧
        α (Projectivization.mk K (e₀ + w.1) (hne w)).rep = (c : K) := by
    intro w
    have hmk : Projectivization.mk K (Projectivization.mk K (e₀ + w.1) (hne w)).rep
        (Projectivization.rep_nonzero _) = Projectivization.mk K (e₀ + w.1) (hne w) :=
      Projectivization.mk_rep _
    rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hmk with ⟨c, hc⟩
    have hc' : (c : K) • (e₀ + w.1) = (Projectivization.mk K (e₀ + w.1) (hne w)).rep := hc
    refine ⟨c, hc', ?_⟩
    rw [← hc', map_smul, map_add, he₀, w.2, add_zero, smul_eq_mul, mul_one]
  have hrep_ne : ∀ w : LinearMap.ker α, α (Projectivization.mk K (e₀ + w.1) (hne w)).rep ≠ 0 := by
    intro w
    rcases hrep_eq w with ⟨c, _, hα⟩
    rw [hα]
    exact c.ne_zero
  refine ⟨{
    toFun := fun w => ⟨Projectivization.mk K (e₀ + w.1) (hne w), hrep_ne w⟩
    invFun := fun p => ⟨(α p.1.rep)⁻¹ • p.1.rep - e₀, by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, inv_mul_cancel₀ p.2, he₀, sub_self]⟩
    left_inv := fun w => by
      apply Subtype.ext
      dsimp only
      rcases hrep_eq w with ⟨c, hc, hα⟩
      rw [hα, ← hc, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
      exact add_sub_cancel_left e₀ w.1
    right_inv := fun p => by
      apply Subtype.ext
      dsimp only
      have hsum : e₀ + ((α p.1.rep)⁻¹ • p.1.rep - e₀) = (α p.1.rep)⁻¹ • p.1.rep :=
        add_sub_cancel e₀ _
      conv_rhs => rw [← Projectivization.mk_rep p.1]
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨(Units.mk0 (α p.1.rep) p.2)⁻¹, ?_⟩
      change (α p.1.rep)⁻¹ • p.1.rep = e₀ + ((α p.1.rep)⁻¹ • p.1.rep - e₀)
      exact hsum.symm
  }⟩
