import OMAStatements.S_mo_72311
import Mathlib

open OMA.S_mo_72311 Module

private theorem exists_dual_one {V : Type*} [AddCommGroup V] [Module ℂ V] {v₀ : V} (hv₀ : v₀ ≠ 0) :
    ∃ φ : V →ₗ[ℂ] ℂ, φ v₀ = 1 := by
  let b := Module.Basis.ofVectorSpace ℂ V
  have hli : LinearIndependent ℂ (fun _ : Unit => v₀) := by
    rw [linearIndependent_unique_iff]; exact hv₀
  let S : Submodule ℂ V := Submodule.span ℂ {v₀}
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  let p : V →ₗ[ℂ] S := Submodule.linearProjOfIsCompl S T hT
  have hmem : ∀ s : S, ∃ z : ℂ, z • v₀ = s.1 := fun s => Submodule.mem_span_singleton.mp s.2
  let c : S →ₗ[ℂ] ℂ :=
    { toFun := fun s => (hmem s).choose
      map_add' := fun s₁ s₂ => by
        have h : ((hmem (s₁ + s₂)).choose - (hmem s₁).choose - (hmem s₂).choose) • v₀ = 0 := by
          simp only [sub_smul, (hmem (s₁ + s₂)).choose_spec, (hmem s₁).choose_spec,
            (hmem s₂).choose_spec, Submodule.coe_add]
          abel
        have := (smul_eq_zero.mp h).resolve_right hv₀
        linear_combination this
      map_smul' := fun r s => by
        have h : ((hmem (r • s)).choose - r * (hmem s).choose) • v₀ = 0 := by
          simp only [sub_smul, mul_smul, (hmem (r • s)).choose_spec, (hmem s).choose_spec,
            Submodule.coe_smul, RingHom.id_apply]
          abel
        have := (smul_eq_zero.mp h).resolve_right hv₀
        linear_combination this }
  refine ⟨c.comp p, ?_⟩
  have hvS : v₀ ∈ S := Submodule.subset_span (Set.mem_singleton v₀)
  have hpv : p v₀ = ⟨v₀, hvS⟩ := Submodule.linearProjOfIsCompl_apply_left hT ⟨v₀, hvS⟩
  simp only [LinearMap.comp_apply, hpv]
  have h1 : (hmem ⟨v₀, hvS⟩).choose • v₀ = v₀ := (hmem ⟨v₀, hvS⟩).choose_spec
  have h2 : ((hmem ⟨v₀, hvS⟩).choose - 1) • v₀ = 0 := by rw [sub_smul, one_smul, h1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀)

private theorem naturallyIso_of_algEquiv
    {Γ ι V W : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : End ℂ V ≃ₐ[ℂ] End ℂ W)
    (X : ι → End ℂ V) (Y : ι → End ℂ W)
    (hXY : ∀ i, e (X i) = Y i)
    (huniq_V : ∀ U : End ℂ V, (∀ i v, U (X i v) = X i (U v)) → ∀ f : End ℂ V, U * f = f * U)
    (act : Γ → ι → ι) (χ : Γ → ι → ℂ) (ρ : Γ → V ≃ₗ[ℂ] V) (σ : Γ → W ≃ₗ[ℂ] W)
    (hcovX : Covariant act χ X ρ) (hcovY : Covariant act χ Y σ) :
    NaturallyIso X Y ρ σ := by
  by_cases hV : Subsingleton V
  · have hEndV : Subsingleton (End ℂ V) := ⟨fun f g => by ext v; exact hV.elim _ _⟩
    have hEndW : Subsingleton (End ℂ W) := e.symm.injective.subsingleton
    have hW : Subsingleton W := ⟨fun w₁ w₂ => by
      by_contra hne
      have h01 : (0 : End ℂ W) = 1 := hEndW.elim _ _
      have hw : w₁ = 0 := by
        have := congrArg (fun f : End ℂ W => f w₁) h01
        simpa using this.symm
      have hw2 : w₂ = 0 := by
        have := congrArg (fun f : End ℂ W => f w₂) h01
        simpa using this.symm
      exact hne (hw.trans hw2.symm)⟩
    let T : V ≃ₗ[ℂ] W :=
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun v => hV.elim _ _
        right_inv := fun w => hW.elim _ _
        map_add' := fun _ _ => (add_zero 0).symm
        map_smul' := fun _ _ => (smul_zero _).symm }
    exact ⟨T, fun _ _ => hW.elim _ _, fun _ _ => ⟨0, fun _ => hW.elim _ _⟩,
      fun _ => ⟨1, one_ne_zero, fun _ => hW.elim _ _⟩, fun _ _ _ _ _ => hW.elim _ _⟩
  · have hVnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨φ₀, hφ₀⟩ := exists_dual_one hv₀
    let P : End ℂ V := φ₀.smulRight v₀
    have hP_apply : ∀ v, P v = φ₀ v • v₀ := fun _ => rfl
    have hP_idem : P * P = P := by ext v; simp [Module.End.mul_apply, hP_apply, hφ₀]
    have hP_ne : P ≠ 0 := fun h => hv₀ (by
      have := congrArg (fun f : End ℂ V => f v₀) h
      simpa [hP_apply, hφ₀] using this)
    have hP_conj : ∀ f : End ℂ V, P * f * P = φ₀ (f v₀) • P := fun f => by
      ext v; simp only [Module.End.mul_apply, hP_apply, map_smul, smul_smul,
        LinearMap.smul_apply, mul_comm]
    let Q : End ℂ W := e P
    have hQ_idem : Q * Q = Q := by rw [← map_mul, hP_idem]
    have hQ_ne : Q ≠ 0 := fun h => hP_ne (e.injective (h.trans (map_zero e).symm))
    have hex_w : ∃ w₁ : W, Q w₁ ≠ 0 := by
      by_contra hall; push Not at hall; exact hQ_ne (LinearMap.ext hall)
    obtain ⟨w₁, hw₁⟩ := hex_w
    let w₀ : W := Q w₁
    have hw₀ : w₀ ≠ 0 := hw₁
    have hQw₀ : Q w₀ = w₀ := by
      change (Q * Q) w₁ = Q w₁; rw [hQ_idem]
    obtain ⟨ψ₀, hψ₀⟩ := exists_dual_one hw₀
    have hQ_range : ∀ w : W, Q w = φ₀ (e.symm (ψ₀.smulRight w) v₀) • w₀ := by
      intro w
      let g : End ℂ W := ψ₀.smulRight w
      have h1 : Q * g * Q = φ₀ (e.symm g v₀) • Q := by
        calc Q * g * Q = e (P * e.symm g * P) := by simp [Q, map_mul, e.apply_symm_apply]
          _ = e (φ₀ (e.symm g v₀) • P) := by rw [hP_conj]
          _ = φ₀ (e.symm g v₀) • Q := by simp [Q, map_smul]
      have := congrArg (fun f : End ℂ W => f w₀) h1
      simpa [Module.End.mul_apply, g, hQw₀, hψ₀] using this
    let Tlin : V →ₗ[ℂ] W :=
      { toFun := fun v => e (φ₀.smulRight v) w₀
        map_add' := fun v₁ v₂ => by
          have hadd : φ₀.smulRight (v₁ + v₂) = φ₀.smulRight v₁ + φ₀.smulRight v₂ := by
            ext u; simp [smul_add]
          rw [hadd, map_add]; rfl
        map_smul' := fun z v => by
          have hsm : φ₀.smulRight (z • v) = z • φ₀.smulRight v := by
            ext u; simp only [LinearMap.smulRight_apply, LinearMap.smul_apply]
            exact smul_comm (φ₀ u) z v
          rw [hsm, map_smul]; rfl }
    let Slin : W →ₗ[ℂ] V :=
      { toFun := fun w => e.symm (ψ₀.smulRight w) v₀
        map_add' := fun w₁ w₂ => by
          have hadd : ψ₀.smulRight (w₁ + w₂) = ψ₀.smulRight w₁ + ψ₀.smulRight w₂ := by
            ext u; simp only [LinearMap.smulRight_apply, LinearMap.add_apply, smul_add]
          rw [hadd, map_add]; rfl
        map_smul' := fun z w => by
          have hsm : ψ₀.smulRight (z • w) = z • ψ₀.smulRight w := by
            ext u; simp only [LinearMap.smulRight_apply, LinearMap.smul_apply]
            exact smul_comm (ψ₀ u) z w
          rw [hsm, map_smul]; rfl }
    have hST : ∀ v : V, Slin (Tlin v) = v := by
      intro v
      have hmul_eq : ψ₀.smulRight (Tlin v) * Q = e (φ₀.smulRight v) * Q := by
        ext w
        simp only [Module.End.mul_apply, hQ_range w, map_smul, LinearMap.smulRight_apply, hψ₀,
          one_smul, Tlin, LinearMap.coe_mk, AddHom.coe_mk]
      have hpre : e.symm (ψ₀.smulRight (Tlin v)) * P = φ₀.smulRight v := by
        apply e.injective
        rw [map_mul, e.apply_symm_apply, hmul_eq]
        rw [show e (φ₀.smulRight v) * Q = e (φ₀.smulRight v * P) by simp [Q, map_mul]]
        congr 1
        ext u; simp [Module.End.mul_apply, hP_apply, hφ₀]
      have := congrArg (fun f : End ℂ V => f v₀) hpre
      simpa [Module.End.mul_apply, hP_apply, hφ₀, Slin] using this
    have hTS : ∀ w : W, Tlin (Slin w) = w := by
      intro w
      have hmul_eq : φ₀.smulRight (Slin w) = e.symm (ψ₀.smulRight w) * P := by
        ext v
        simp only [Module.End.mul_apply, hP_apply, map_smul, LinearMap.smulRight_apply,
          Slin, LinearMap.coe_mk, AddHom.coe_mk]
      change e (φ₀.smulRight (Slin w)) w₀ = w
      rw [hmul_eq, map_mul, e.apply_symm_apply]
      change ψ₀.smulRight w (Q w₀) = w
      rw [hQw₀, LinearMap.smulRight_apply, hψ₀, one_smul]
    let T : V ≃ₗ[ℂ] W := LinearEquiv.ofLinear Tlin Slin (LinearMap.ext hTS) (LinearMap.ext hST)
    have hT_int : ∀ i v, T (X i v) = Y i (T v) := by
      intro i v
      change e (φ₀.smulRight (X i v)) w₀ = Y i (e (φ₀.smulRight v) w₀)
      have hmul : X i * φ₀.smulRight v = φ₀.smulRight (X i v) := by
        ext u; simp [Module.End.mul_apply]
      rw [← hmul, map_mul, hXY i]; rfl
    have huniq : ∀ T' : V →ₗ[ℂ] W, (∀ i v, T' (X i v) = Y i (T' v)) → ∃ z : ℂ, ∀ v, T' v = z • T v := by
      intro T' hT'
      let U : End ℂ V := T.symm.toLinearMap.comp T'
      have hU_comm : ∀ i v, U (X i v) = X i (U v) := by
        intro i v
        apply T.injective
        simp only [U, LinearMap.comp_apply, LinearEquiv.coe_coe, T.apply_symm_apply, hT' i v,
          hT_int i (T.symm (T' v))]
      have hU_all := huniq_V U hU_comm
      refine ⟨φ₀ (U v₀), fun v => ?_⟩
      have hUv : U v = φ₀ (U v₀) • v := by
        have h := congrArg (fun f : End ℂ V => f v₀) (hU_all (φ₀.smulRight v))
        simpa [Module.End.mul_apply, hφ₀, map_smul] using h
      calc T' v = T (U v) := by simp [U]
        _ = T (φ₀ (U v₀) • v) := by rw [hUv]
        _ = φ₀ (U v₀) • T v := map_smul T _ _
    have hproj : ∀ γ : Γ, ∃ s : ℂ, s ≠ 0 ∧ ∀ v, T (ρ γ v) = s • σ γ (T v) := by
      intro γ
      let T' : V →ₗ[ℂ] W := (σ γ).symm.toLinearMap.comp (T.toLinearMap.comp (ρ γ).toLinearMap)
      have hT'_int : ∀ i v, T' (X i v) = Y i (T' v) := by
        intro i v
        apply (σ γ).injective
        simp only [T', LinearMap.comp_apply, LinearEquiv.coe_coe, (σ γ).apply_symm_apply]
        rw [hcovX γ i v, map_smul, hT_int (act γ i) (ρ γ v)]
        rw [hcovY γ i ((σ γ).symm (T (ρ γ v))), (σ γ).apply_symm_apply]
      obtain ⟨s, hs⟩ := huniq T' hT'_int
      have hTs : ∀ v, T (ρ γ v) = s • σ γ (T v) := fun v => by
        have := congrArg (σ γ) (hs v)
        simpa [T', map_smul] using this
      have hs_ne : s ≠ 0 := by
        intro h0
        have := hTs v₀
        rw [h0, zero_smul] at this
        exact hv₀ ((ρ γ).injective (T.injective (by simpa using this)))
      exact ⟨s, hs_ne, hTs⟩
    refine ⟨T, hT_int, huniq, hproj, ?_⟩
    intro hρ hσ hperf
    let sOf : Γ → ℂˣ := fun γ => Units.mk0 (hproj γ).choose (hproj γ).choose_spec.1
    have hsOf : ∀ γ v, T (ρ γ v) = (sOf γ : ℂ) • σ γ (T v) :=
      fun γ v => (hproj γ).choose_spec.2 v
    let sHom : Γ →* ℂˣ :=
      { toFun := sOf
        map_one' := by
          ext; change (sOf 1 : ℂ) = 1
          have h1 : T (ρ 1 v₀) = (sOf 1 : ℂ) • σ 1 (T v₀) := hsOf 1 v₀
          have hρ1 : ρ 1 v₀ = v₀ := by
            apply (ρ 1).injective; simpa using (hρ 1 1 v₀).symm
          have hσ1 : σ 1 (T v₀) = T v₀ := by
            apply (σ 1).injective; simpa using (hσ 1 1 (T v₀)).symm
          rw [hρ1, hσ1] at h1
          have : ((sOf 1 : ℂ) - 1) • T v₀ = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right (fun h => hv₀ (T.injective (by simpa using h))))
        map_mul' := fun γ δ => by
          ext; change (sOf (γ * δ) : ℂ) = (sOf γ : ℂ) * (sOf δ : ℂ)
          have h1 := hsOf (γ * δ) v₀
          have h2 : T (ρ (γ * δ) v₀) = ((sOf γ : ℂ) * (sOf δ : ℂ)) • σ (γ * δ) (T v₀) := by
            rw [hρ γ δ v₀, hsOf γ (ρ δ v₀), hsOf δ v₀, map_smul, smul_smul, ← hσ γ δ (T v₀)]
          rw [h2] at h1
          have : ((sOf (γ * δ) : ℂ) - (sOf γ : ℂ) * (sOf δ : ℂ)) • σ (γ * δ) (T v₀) = 0 := by
            rw [sub_smul, h1, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right (fun h =>
            hv₀ (T.injective ((σ (γ * δ)).injective (by simpa using h))))) }
    have hker : commutator Γ ≤ sHom.ker := by
      rw [commutator_eq_closure]
      refine (Subgroup.closure_le sHom.ker).mpr ?_
      rintro _ ⟨γ, δ, rfl⟩
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_inv]
      exact by rw [mul_inv_cancel_comm, mul_inv_cancel]
    have htriv : ∀ γ : Γ, sHom γ = 1 := fun γ => by
      have : γ ∈ sHom.ker := hker (by rw [hperf.commutator_eq_top]; trivial)
      exact this
    intro γ v
    rw [hsOf γ v, show (sOf γ : ℂ) = 1 from congrArg Units.val (htriv γ), one_smul]

private theorem heisenberg_li {E U : Type*} [AddCommGroup E] [Fintype E]
    [AddCommGroup U] [Module ℂ U] [Nontrivial U]
    {c : E → E → ℂ} (hc_ne : ∀ a b, c a b ≠ 0)
    (hc_nd : ∀ a, a ≠ 0 → ∃ b, c a b ≠ c b a)
    (Z : E → End ℂ U) (hZ : IsHeisenberg c Z) : LinearIndependent ℂ Z := by
      have hZ_ne : ∀ a : E, Z a ≠ 0 := by
        intro a ha
        have h1 : Z (-a) * Z a = c (-a) a • (1 : End ℂ U) := by
          rw [hZ.mul, neg_add_cancel, hZ.zero]
        rw [ha, mul_zero] at h1
        have h1_ne : (1 : End ℂ U) ≠ 0 := by
          obtain ⟨u, hu⟩ := exists_ne (0 : U)
          intro h; exact hu (by have := congrArg (fun f : End ℂ U => f u) h; simpa using this)
        exact hc_ne (-a) a ((smul_eq_zero.mp h1.symm).resolve_right h1_ne)
      have hc0 : ∀ b : E, c b 0 = 1 ∧ c 0 b = 1 := fun b => by
        have h1 : c b 0 • Z b = (1 : ℂ) • Z b := by
          rw [one_smul]
          calc c b 0 • Z b = c b 0 • Z (b + 0) := by rw [add_zero]
            _ = Z b * Z 0 := (hZ.mul b 0).symm
            _ = Z b := by rw [hZ.zero, mul_one]
        have h2 : c 0 b • Z b = (1 : ℂ) • Z b := by
          rw [one_smul]
          calc c 0 b • Z b = c 0 b • Z (0 + b) := by rw [zero_add]
            _ = Z 0 * Z b := (hZ.mul 0 b).symm
            _ = Z b := by rw [hZ.zero, one_mul]
        constructor
        · exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_right (hZ_ne b))
        · exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h2, sub_self])).resolve_right (hZ_ne b))
      rw [Fintype.linearIndependent_iff]
      intro α hα
      classical
      by_contra hnot
      push Not at hnot
      have hex_k : ∃ k : ℕ, ∃ (β : E → ℂ), (∑ a, β a • Z a) = 0 ∧
          (Finset.univ.filter fun a => β a ≠ 0).card = k ∧ 0 < k := by
        obtain ⟨a, ha⟩ := hnot
        refine ⟨_, α, hα, rfl, Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩⟩
      let k := Nat.find hex_k
      obtain ⟨β, hβ_sum, hβ_card, hk_pos⟩ := Nat.find_spec hex_k
      let supp := Finset.univ.filter fun a => β a ≠ 0
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (hβ_card.symm ▸ hk_pos)
      let γ : E → ℂ := fun x => β (x + a₀) * c (-a₀) (x + a₀)
      have hγ_sum : (∑ x : E, γ x • Z x) = 0 := by
        have h1 : Z (-a₀) * (∑ a : E, β a • Z a) = 0 := by rw [hβ_sum, mul_zero]
        rw [Finset.mul_sum] at h1
        have h2 : (∑ a : E, β a • (Z (-a₀) * Z a)) = ∑ a : E, (β a * c (-a₀) a) • Z (-a₀ + a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hZ.mul, smul_smul]
        rw [Finset.sum_congr rfl fun a _ => mul_smul_comm _ _ _, h2] at h1
        rw [← Equiv.sum_comp (Equiv.addRight a₀) (fun a => (β a * c (-a₀) a) • Z (-a₀ + a))] at h1
        simpa [γ, add_comm, add_left_comm, add_assoc] using h1
      have hγ_supp : (Finset.univ.filter fun x => γ x ≠ 0).card = k := by
        trans (Finset.univ.filter fun a => β a ≠ 0).card
        swap
        exact hβ_card
        refine Finset.card_bij (fun x _ => x + a₀) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, γ, mul_ne_zero_iff] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩
        · intro x₁ _ x₂ _ h; exact add_right_cancel h
        · intro a ha
          refine ⟨a - a₀, ?_, sub_add_cancel a a₀⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          dsimp [γ]; rw [sub_add_cancel]
          exact mul_ne_zero ha (hc_ne _ _)
      have hγ0 : γ 0 ≠ 0 := by
        simp only [γ, zero_add]
        exact mul_ne_zero (Finset.mem_filter.mp ha₀).2 (hc_ne _ _)
      by_cases h1 : k = 1
      · have hsingleton : (Finset.univ.filter fun x => γ x ≠ 0) = {0} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ0⟩,
            fun x hx => Finset.card_le_one.mp (hγ_supp.trans h1).le x hx 0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ0⟩)⟩
        have hsum0 : γ 0 • Z 0 = 0 := by
          rw [← hγ_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => γ x ≠ 0)]
          have hzero : ∑ x ∈ Finset.univ.filter (fun x => ¬ γ x ≠ 0), γ x • Z x = 0 :=
            Finset.sum_eq_zero fun x hx => by
              have : γ x = 0 := not_not.mp (Finset.mem_filter.mp hx).2
              simp [this]
          rw [hzero, add_zero, hsingleton, Finset.sum_singleton]
        exact hγ0 ((smul_eq_zero.mp hsum0).resolve_right (hZ_ne 0))
      · have hge2 : 1 < k := by omega
        have hex_nz : ∃ a₁ ∈ Finset.univ.filter (fun x => γ x ≠ 0), a₁ ≠ 0 := by
          by_contra hall; push Not at hall
          have hle : (Finset.univ.filter fun x => γ x ≠ 0).card ≤ 1 :=
            Finset.card_le_one.mpr fun x hx y hy => (hall x hx).trans (hall y hy).symm
          omega
        obtain ⟨a₁, ha₁_mem, ha₁_ne⟩ := hex_nz
        obtain ⟨b, hcb⟩ := hc_nd a₁ ha₁_ne
        let μ : ℂ := c b a₁ / c a₁ b
        have hμ_ne : μ ≠ 1 := fun h => hcb ((div_eq_one_iff_eq (hc_ne a₁ b)).mp h).symm
        let δ : E → ℂ := fun x => γ x * (c b x - μ * c x b) / c x b
        have hδ_sum : (∑ x : E, δ x • Z x) = 0 := by
          have hcomm : ∀ x : E, Z b * Z x = (c b x / c x b) • (Z x * Z b) := fun x => by
            rw [hZ.mul b x, hZ.mul x b, add_comm x b, smul_smul]
            congr 1; field_simp [hc_ne x b]
          have h1 : ∑ x : E, (γ x * (c b x / c x b)) • (Z x * Z b) = 0 := by
            have h := congrArg (fun f => Z b * f) hγ_sum
            simp only [mul_zero, Finset.mul_sum, mul_smul_comm, hcomm, smul_smul] at h
            exact h
          have h2 : ∑ x : E, (γ x * μ) • (Z x * Z b) = 0 := by
            have h := congrArg (fun f => μ • (f * Z b)) hγ_sum
            simp only [zero_mul, smul_zero, Finset.sum_mul, smul_mul_assoc,
              Finset.smul_sum, smul_smul] at h
            convert h using 2 with x; ring_nf
          have hlin : ∑ x : E, δ x • (Z x * Z b) = 0 := by
            have hs := sub_eq_zero.mpr (h1.trans h2.symm)
            rw [← Finset.sum_sub_distrib] at hs
            convert hs using 2 with x
            rw [← sub_smul]; congr 1; dsimp [δ]; field_simp [hc_ne x b]
          have hfin := congrArg (fun f => f * Z (-b)) hlin
          simp only [zero_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc, hZ.mul b (-b),
            add_neg_cancel, hZ.zero, mul_smul_comm, mul_one, smul_smul] at hfin
          have hfin' : (c b (-b)) • (∑ x : E, δ x • Z x) = 0 := by
            rw [Finset.smul_sum]
            convert hfin using 2 with x; rw [smul_smul]; congr 1; ring
          exact (smul_eq_zero.mp hfin').resolve_left (hc_ne b (-b))
        have hδ_pos : 0 < (Finset.univ.filter fun x => δ x ≠ 0).card := by
          refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          dsimp [δ]; rw [(hc0 b).1, (hc0 b).2]
          exact div_ne_zero (mul_ne_zero hγ0 (fun h => hμ_ne (by linear_combination -h))) one_ne_zero
        have hδ_lt : (Finset.univ.filter fun x => δ x ≠ 0).card < k := by
          rw [← hγ_supp]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, δ] at hx ⊢
            intro h0; simp [h0] at hx
          · intro heq
            have : a₁ ∈ Finset.univ.filter (fun x => δ x ≠ 0) := heq.symm ▸ ha₁_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, δ] at this
            apply this
            dsimp [μ]; field_simp [hc_ne a₁ b]; ring
        exact Nat.find_min hex_k hδ_lt ⟨δ, hδ_sum, rfl, hδ_pos⟩

theorem OMA.solution : type_of% @OMA.S_mo_72311.main := by
  constructor
  · intro Γ V W A _ _ _ _ _ _ _ p q hp hq hker act χ ρ σ hcovp hcovq
    let eFun : End ℂ V → End ℂ W := fun f => q (hp f).choose
    have he_eq : ∀ a : A, eFun (p a) = q a := fun a => by
      have h0 : p ((hp (p a)).choose - a) = 0 := by
        rw [map_sub, (hp (p a)).choose_spec, sub_self]
      have h1 : q ((hp (p a)).choose - a) = 0 := (hker _).mp h0
      exact sub_eq_zero.mp (by rwa [map_sub] at h1)
    let eInv : End ℂ W → End ℂ V := fun g => p (hq g).choose
    have hei_eq : ∀ a : A, eInv (q a) = p a := fun a => by
      have h0 : q ((hq (q a)).choose - a) = 0 := by
        rw [map_sub, (hq (q a)).choose_spec, sub_self]
      have h1 : p ((hq (q a)).choose - a) = 0 := (hker _).mpr h0
      exact sub_eq_zero.mp (by rwa [map_sub] at h1)
    let e : End ℂ V ≃ₐ[ℂ] End ℂ W :=
      { toFun := eFun
        invFun := eInv
        left_inv := fun f => by
          obtain ⟨a, rfl⟩ := hp f; rw [he_eq, hei_eq]
        right_inv := fun g => by
          obtain ⟨a, rfl⟩ := hq g; rw [hei_eq, he_eq]
        map_mul' := fun f₁ f₂ => by
          obtain ⟨a₁, rfl⟩ := hp f₁; obtain ⟨a₂, rfl⟩ := hp f₂
          rw [← map_mul, he_eq, he_eq, he_eq, map_mul]
        map_add' := fun f₁ f₂ => by
          obtain ⟨a₁, rfl⟩ := hp f₁; obtain ⟨a₂, rfl⟩ := hp f₂
          rw [← map_add, he_eq, he_eq, he_eq, map_add]
        commutes' := fun z => by
          have : algebraMap ℂ (End ℂ V) z = p (algebraMap ℂ A z) := (p.commutes z).symm
          rw [this, he_eq, q.commutes z] }
    exact naturallyIso_of_algEquiv e p q he_eq
      (fun U hU f => by
        obtain ⟨a, rfl⟩ := hp f
        ext v; exact hU a v)
      act χ ρ σ hcovp hcovq
  · intro Γ V W E _ _ _ _ _ _ _ c hc_ne hc_nd X Y hX hY hdimV hdimW act χ ρ σ hcovX hcovY
    have hEpos : 0 < Nat.card E := Nat.card_pos
    have hVpos : 0 < finrank ℂ V := by
      by_contra h0; push Not at h0
      have : finrank ℂ V = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, zero_pow two_ne_zero] at hdimV; omega
    have hWpos : 0 < finrank ℂ W := by
      by_contra h0; push Not at h0
      have : finrank ℂ W = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, zero_pow two_ne_zero] at hdimW; omega
    haveI : FiniteDimensional ℂ V := Module.finite_of_finrank_pos hVpos
    haveI : FiniteDimensional ℂ W := Module.finite_of_finrank_pos hWpos
    haveI : Fintype E := Fintype.ofFinite E
    haveI : Nontrivial V := Module.nontrivial_of_finrank_pos hVpos
    haveI : Nontrivial W := Module.nontrivial_of_finrank_pos hWpos
    have hliX : LinearIndependent ℂ X := heisenberg_li hc_ne hc_nd X hX
    have hliY : LinearIndependent ℂ Y := heisenberg_li hc_ne hc_nd Y hY
    have hcardE : Fintype.card E = Nat.card E := (Nat.card_eq_fintype_card).symm
    have hspanX : Submodule.span ℂ (Set.range X) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hliX, Module.finrank_linearMap ℂ ℂ V V, hcardE, ← hdimV, sq]
    have hspanY : Submodule.span ℂ (Set.range Y) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hliY, Module.finrank_linearMap ℂ ℂ W W, hcardE, ← hdimW, sq]
    let bX : Module.Basis E ℂ (End ℂ V) := Module.Basis.mk hliX hspanX.ge
    let bY : Module.Basis E ℂ (End ℂ W) := Module.Basis.mk hliY hspanY.ge
    let eLin : End ℂ V ≃ₗ[ℂ] End ℂ W := bX.equivFun.trans bY.equivFun.symm
    have heX : ∀ a : E, eLin (X a) = Y a := fun a => by
      have h1 : bX a = X a := Module.Basis.mk_apply hliX hspanX.ge a
      have h2 : bY a = Y a := Module.Basis.mk_apply hliY hspanY.ge a
      rw [← h1, ← h2]
      apply bY.equivFun.injective
      change bY.equivFun (bY.equivFun.symm (bX.equivFun (bX a))) = bY.equivFun (bY a)
      rw [LinearEquiv.apply_symm_apply]
      ext j
      simp [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have he_mul : ∀ f g : End ℂ V, eLin (f * g) = eLin f * eLin g := by
      intro f g
      have hrepr : ∀ h : End ℂ V, h = ∑ a : E, bX.repr h a • X a := fun h => by
        have hs := (bX.sum_repr h).symm
        simpa only [bX, Module.Basis.mk_apply] using hs
      have hf := hrepr f
      have hg := hrepr g
      rw [hf, hg, Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hX.mul, smul_smul,
        map_sum, map_smul, heX]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hY.mul, smul_smul]
    let e : End ℂ V ≃ₐ[ℂ] End ℂ W :=
      { toFun := eLin
        invFun := eLin.symm
        left_inv := eLin.left_inv
        right_inv := eLin.right_inv
        map_add' := eLin.map_add
        map_mul' := he_mul
        commutes' := fun z => by
          change eLin (z • (1 : End ℂ V)) = z • (1 : End ℂ W)
          rw [map_smul, ← hX.zero, heX 0, hY.zero] }
    exact naturallyIso_of_algEquiv e X Y heX
      (fun U hU f => by
        have hf : f = ∑ a : E, bX.repr f a • X a := by
          have hs := (bX.sum_repr f).symm
          simpa only [bX, Module.Basis.mk_apply] using hs
        rw [hf, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul_comm, smul_mul_assoc]
        congr 1; ext v; exact hU a v)
      act χ ρ σ hcovX hcovY
