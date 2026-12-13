import OMAStatements.S_mo_272931
import Mathlib.LinearAlgebra.Basis.VectorSpace

theorem OMA.solution : type_of% @OMA.S_mo_272931.main := by
  intro K H _ _ _ _ h hdim Γ b
  let bv : Fin h → H := fun i => (b i : H)
  -- For each ω, w ↦ ω (Fin.snoc bv w) is linear in w and vanishes on Γ
  let evalW : AlternatingMap K H K (Fin (h + 1)) → H →ₗ[K] K := fun ω =>
    { toFun := fun w => ω (Fin.snoc bv w)
      map_add' := fun w₁ w₂ => by
        have h1 : (Fin.snoc bv (w₁ + w₂) : Fin (h + 1) → H) =
            Function.update (Fin.snoc bv w₁ : Fin (h + 1) → H) (Fin.last h) (w₁ + w₂) := by
          ext j
          refine Fin.lastCases ?_ ?_ j <;> simp
        have h2 : (Fin.snoc bv w₁ : Fin (h + 1) → H) =
            Function.update (Fin.snoc bv w₁ : Fin (h + 1) → H) (Fin.last h) w₁ := by
          ext j
          refine Fin.lastCases ?_ ?_ j <;> simp
        have h3 : (Fin.snoc bv w₂ : Fin (h + 1) → H) =
            Function.update (Fin.snoc bv w₁ : Fin (h + 1) → H) (Fin.last h) w₂ := by
          ext j
          refine Fin.lastCases ?_ ?_ j <;> simp
        rw [h1, ω.map_update_add, ← h2, ← h3]
      map_smul' := fun c w => by
        have h1 : (Fin.snoc bv (c • w) : Fin (h + 1) → H) =
            Function.update (Fin.snoc bv w : Fin (h + 1) → H) (Fin.last h) (c • w) := by
          ext j
          refine Fin.lastCases ?_ ?_ j <;> simp
        have h2 : (Fin.snoc bv w : Fin (h + 1) → H) =
            Function.update (Fin.snoc bv w : Fin (h + 1) → H) (Fin.last h) w := by
          ext j
          refine Fin.lastCases ?_ ?_ j <;> simp
        rw [h1, ω.map_update_smul, ← h2]
        rfl }
  have heval_vanish : ∀ (ω : AlternatingMap K H K (Fin (h + 1))) (w : H),
      w ∈ Γ → evalW ω w = 0 := by
    intro ω w hw
    have hrep : w = ∑ i : Fin h, b.repr ⟨w, hw⟩ i • bv i := by
      have hsum := b.sum_repr ⟨w, hw⟩
      have hval := congrArg Subtype.val hsum
      exact hval.symm.trans (by rw [AddSubmonoidClass.coe_finset_sum]; simp [bv])
    rw [hrep, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    have hzero : evalW ω (bv i) = 0 := by
      change ω (Fin.snoc bv (bv i)) = 0
      refine ω.map_eq_zero_of_eq (Fin.snoc bv (bv i)) (i := i.castSucc) (j := Fin.last h) ?_ ?_
      · simp
      · exact Fin.castSucc_ne_last i
    rw [hzero, smul_zero]
  let Φ : AlternatingMap K H K (Fin (h + 1)) →ₗ[K] ((H ⧸ Γ) →ₗ[K] K) :=
    { toFun := fun ω => Submodule.liftQ Γ (evalW ω) (fun w hw => heval_vanish ω w hw)
      map_add' := fun ω₁ ω₂ => by
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on Γ q fun w => rfl
      map_smul' := fun c ω => by
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on Γ q fun w => rfl }
  -- Pick u ∈ H \ Γ since finrank Γ = h < h + 1 = finrank H
  have hΓ_ne_top : Γ ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank K Γ = h := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have h2 : Module.finrank K Γ = Module.finrank K H := by
      rw [htop]
      exact finrank_top K H
    omega
  have hex_u : ∃ u : H, u ∉ Γ := by
    by_contra hall
    push Not at hall
    apply hΓ_ne_top
    rw [eq_top_iff]
    intro x _
    exact hall x
  rcases hex_u with ⟨u, hu⟩
  -- Extend bv by u to a basis B : Basis (Fin (h + 1)) K H
  let Bv : Fin (h + 1) → H := Fin.snoc bv u
  have hli : LinearIndependent K Bv := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : (∑ i : Fin h, g i.castSucc • bv i) + g (Fin.last h) • u = 0 := by
      simpa [Bv, Fin.sum_univ_castSucc] using hg
    have hlast : g (Fin.last h) = 0 := by
      by_contra hne
      have hu_eq : u = -(g (Fin.last h))⁻¹ • ∑ i : Fin h, g i.castSucc • bv i := by
        have h1 : g (Fin.last h) • u = -(∑ i : Fin h, g i.castSucc • bv i) :=
          eq_neg_of_add_eq_zero_right hsplit
        calc u = (g (Fin.last h))⁻¹ • (g (Fin.last h) • u) := by
                rw [inv_smul_smul₀ hne]
          _ = (g (Fin.last h))⁻¹ • (-(∑ i : Fin h, g i.castSucc • bv i)) := by rw [h1]
          _ = -(g (Fin.last h))⁻¹ • ∑ i : Fin h, g i.castSucc • bv i := by
                rw [smul_neg, neg_smul]
      have hmem : u ∈ Γ := by
        rw [hu_eq]
        refine Γ.smul_mem _ (Γ.sum_mem fun i _ => Γ.smul_mem _ (b i).2)
      exact hu hmem
    rw [hlast, zero_smul, add_zero] at hsplit
    have hcast : ∀ i : Fin h, g i.castSucc = 0 := by
      have hsumΓ : (∑ i : Fin h, g i.castSucc • b i : Γ) = 0 := by
        apply Subtype.ext
        simpa [bv] using hsplit
      exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => g i.castSucc) hsumΓ
    intro j
    refine Fin.lastCases hlast hcast j
  let B : Module.Basis (Fin (h + 1)) K H :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
  have hB_apply : (B : Fin (h + 1) → H) = Bv :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli _
  -- Prove Φ is bijective
  have hbij : Function.Bijective Φ := by
    constructor
    · -- Injective
      rw [injective_iff_map_eq_zero]
      intro ω hω
      have hωu : ω Bv = 0 := by
        have := LinearMap.congr_fun hω (Submodule.Quotient.mk u)
        exact this
      have hωB : ω B = 0 := by
        rw [hB_apply]
        exact hωu
      exact (AlternatingMap.map_basis_eq_zero_iff B ω).mp hωB
    · -- Surjective
      intro f
      refine ⟨f (Submodule.Quotient.mk u) • B.det, ?_⟩
      apply LinearMap.ext
      intro q
      refine Submodule.Quotient.induction_on Γ q fun w => ?_
      have hw_rep : w = (∑ i : Fin h, B.repr w i.castSucc • bv i) + B.repr w (Fin.last h) • u := by
        have hsum := B.sum_repr w
        rw [Fin.sum_univ_castSucc] at hsum
        have h1 : ∀ i : Fin h, B i.castSucc = bv i := fun i => by
          rw [congrFun hB_apply i.castSucc]
          simp [Bv]
        have h2 : B (Fin.last h) = u := by
          rw [congrFun hB_apply (Fin.last h)]
          simp [Bv]
        simp_rw [h1, h2] at hsum
        exact hsum.symm
      have hq_eq : (Submodule.Quotient.mk w : H ⧸ Γ) =
          B.repr w (Fin.last h) • Submodule.Quotient.mk u := by
        have hsub : w - B.repr w (Fin.last h) • u ∈ Γ := by
          have : w - B.repr w (Fin.last h) • u = ∑ i : Fin h, B.repr w i.castSucc • bv i :=
            (sub_eq_iff_eq_add.mpr hw_rep)
          rw [this]
          exact Γ.sum_mem fun i _ => Γ.smul_mem _ (b i).2
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        exact hsub
      rw [hq_eq, map_smul, map_smul, map_smul]
      congr 1
      simp only [LinearMap.smul_apply]
      change f (Submodule.Quotient.mk u) • B.det Bv = f (Submodule.Quotient.mk u)
      rw [← hB_apply, B.det_self, smul_eq_mul, mul_one]
  refine ⟨LinearEquiv.ofBijective Φ hbij, fun ω w => rfl⟩
