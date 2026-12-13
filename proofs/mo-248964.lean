import OMAStatements.S_mo_248964

/-!
Proof for MathOverflow 248964: every automorphism permutes finite-index normal subgroups
(so `finiteResidual G` is characteristic and normal), and any non-identity element of
`G ⧸ finiteResidual G` avoids the kernel of the induced map `G ⧸ finiteResidual G →* G ⧸ N`.
Credit: @yhay81
-/

open OMA.S_mo_248964

theorem OMA.solution : type_of% @OMA.S_mo_248964.main := by
  intro G _
  have hmem : ∀ g : G, g ∈ finiteResidual G ↔
      ∀ (N : Subgroup G), N.Normal → Finite (G ⧸ N) → g ∈ N := by
    intro g
    simp [finiteResidual, Subgroup.mem_iInf]
  have hcomap_fin : ∀ (ψ : MulAut G) (N : Subgroup G) (hNn : N.Normal),
      Finite (G ⧸ N) →
        (N.comap ψ.toMonoidHom).Normal ∧ Finite (G ⧸ N.comap ψ.toMonoidHom) := by
    intro ψ N hNn hNfin
    let M : Subgroup G := N.comap ψ.toMonoidHom
    have hMn : M.Normal :=
      ⟨fun a ha b => by
        change ψ (b * a * b⁻¹) ∈ N
        rw [map_mul, map_mul, map_inv]
        exact hNn.conj_mem (ψ a) ha (ψ b)⟩
    have hMfin : Finite (G ⧸ M) := by
      let f : G ⧸ M →* G ⧸ N :=
        QuotientGroup.lift M ((QuotientGroup.mk' N).comp ψ.toMonoidHom) (fun a ha => by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            QuotientGroup.eq_one_iff]
          exact ha)
      have hfinj : Function.Injective f := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        intro q hq
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        rw [MonoidHom.mem_ker] at hq
        change QuotientGroup.mk (ψ a) = (1 : G ⧸ N) at hq
        rw [QuotientGroup.eq_one_iff] at hq
        exact (QuotientGroup.eq_one_iff a).mpr hq
      exact Finite.of_injective f hfinj
    exact ⟨hMn, hMfin⟩
  have hchar : ∀ φ : MulAut G, (finiteResidual G).comap φ.toMonoidHom = finiteResidual G := by
    intro φ
    ext g
    simp only [Subgroup.mem_comap, hmem]
    constructor
    · intro h N hNn hNfin
      obtain ⟨hMn, hMfin⟩ := hcomap_fin φ.symm N hNn hNfin
      have h1 : φ g ∈ N.comap φ.symm.toMonoidHom := h _ hMn hMfin
      change φ.symm (φ g) ∈ N at h1
      rwa [MulEquiv.symm_apply_apply] at h1
    · intro h N hNn hNfin
      obtain ⟨hMn, hMfin⟩ := hcomap_fin φ N hNn hNfin
      exact h _ hMn hMfin
  have hnorm : (finiteResidual G).Normal := by
    refine ⟨fun a ha b => ?_⟩
    have h := hchar (MulAut.conj b)
    have ha' : a ∈ (finiteResidual G).comap (MulAut.conj b).toMonoidHom := by
      rwa [h]
    exact ha'
  refine ⟨hchar, hnorm, ?_⟩
  let _ := hnorm
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hg : g ∉ finiteResidual G := fun hmem' => hx ((QuotientGroup.eq_one_iff g).mpr hmem')
  rw [hmem] at hg
  push Not at hg
  obtain ⟨N, hNn, hNfin, hgN⟩ := hg
  let π : G ⧸ finiteResidual G →* G ⧸ N :=
    QuotientGroup.lift (finiteResidual G) (QuotientGroup.mk' N) (fun a ha => by
      rw [MonoidHom.mem_ker, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact (hmem a).mp ha N hNn hNfin)
  refine ⟨π.ker, π.normal_ker, ?_, ?_⟩
  · have hinj : Function.Injective (QuotientGroup.kerLift π) :=
      QuotientGroup.kerLift_injective π
    exact Finite.of_injective (QuotientGroup.kerLift π) hinj
  · intro hker
    rw [MonoidHom.mem_ker] at hker
    change QuotientGroup.mk g = (1 : G ⧸ N) at hker
    rw [QuotientGroup.eq_one_iff] at hker
    exact hgN hker
