import OMAStatements.S_mo_212332

open scoped Pointwise

private lemma S3_center_trivial (σ : Equiv.Perm (Fin 3))
    (h : ∀ τ : Equiv.Perm (Fin 3), τ * σ * τ⁻¹ = σ) : σ = 1 := by
  have hcheck : ∀ σ : Equiv.Perm (Fin 3),
      (∀ τ : Equiv.Perm (Fin 3), τ * σ * τ⁻¹ = σ) → σ = 1 := by decide
  exact hcheck σ h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212332.main) := by
  rintro ⟨m, ⟨⟨r, s, n, L, _, ⟨eAuto⟩, ⟨ePara⟩, _⟩, _⟩⟩
  let A := OMA.S_mo_212332.autotopismGroup L
  let P := OMA.S_mo_212332.autoparatopismGroup L
  have hAP : A ≤ P := by
    intro a ha
    have ha_blk : ∀ t : Fin 3, a • OMA.S_mo_212332.blk (r := r) (s := s) (n := n) t =
        OMA.S_mo_212332.blk t := fun t => (Subgroup.mem_iInf.mp ha.1) t
    have ha_cells : a • OMA.S_mo_212332.cells L = OMA.S_mo_212332.cells L := ha.2
    refine ⟨?_, ha_cells⟩
    change a • OMA.S_mo_212332.blocks r s n = OMA.S_mo_212332.blocks r s n
    ext B
    constructor
    · rintro ⟨B', ⟨t, rfl⟩, rfl⟩
      exact ⟨t, (ha_blk t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨OMA.S_mo_212332.blk t, ⟨t, rfl⟩, ha_blk t⟩
  let N : Subgroup P := A.subgroupOf P
  have hN_norm : N.Normal := by
    constructor
    intro a ha g
    have ha_blk : ∀ t : Fin 3, a.1 • OMA.S_mo_212332.blk (r := r) (s := s) (n := n) t =
        OMA.S_mo_212332.blk t := fun t => (Subgroup.mem_iInf.mp ha.1) t
    have ha_cells : a.1 • OMA.S_mo_212332.cells L = OMA.S_mo_212332.cells L := ha.2
    have hg_inv_blks : g.1⁻¹ • OMA.S_mo_212332.blocks r s n = OMA.S_mo_212332.blocks r s n :=
      (P.inv_mem g.2).1
    have hg_inv_cells : g.1⁻¹ • OMA.S_mo_212332.cells L = OMA.S_mo_212332.cells L :=
      (P.inv_mem g.2).2
    refine ⟨Subgroup.mem_iInf.mpr fun t => ?_, ?_⟩
    · change (g.1 * a.1 * g.1⁻¹) • OMA.S_mo_212332.blk t = OMA.S_mo_212332.blk t
      have hmem : g.1⁻¹ • OMA.S_mo_212332.blk (r := r) (s := s) (n := n) t ∈
          OMA.S_mo_212332.blocks r s n := by
        rw [← hg_inv_blks]
        exact ⟨OMA.S_mo_212332.blk t, ⟨t, rfl⟩, rfl⟩
      obtain ⟨t', ht'⟩ := hmem
      dsimp only at ht'
      rw [mul_smul, mul_smul, ← ht', ha_blk t', ht', smul_inv_smul]
    · change (g.1 * a.1 * g.1⁻¹) • OMA.S_mo_212332.cells L = OMA.S_mo_212332.cells L
      rw [mul_smul, mul_smul, hg_inv_cells, ha_cells, g.2.2]
  let K : Subgroup (Equiv.Perm (Fin 3)) := N.map ePara.toMonoidHom
  have hK_norm : K.Normal := hN_norm.map ePara.toMonoidHom ePara.surjective
  have hN_card : Nat.card N = 2 := by
    have heq : N ≃ A := Subgroup.subgroupOfEquivOfLe hAP
    rw [Nat.card_congr heq, Nat.card_congr eAuto.toEquiv]
    simp
  have hK_card : Nat.card K = 2 := by
    have heq : N ≃ K :=
      { toFun := fun x => ⟨ePara x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨ePara.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2
          rw [← hxy]; change ePara.symm (ePara x) ∈ N
          rw [ePara.symm_apply_apply]; exact hx⟩
        left_inv := fun x => Subtype.ext (ePara.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (ePara.apply_symm_apply y.1) }
    rw [← Nat.card_congr heq, hN_card]
  have hσ_ex : ∃ σ ∈ K, σ ≠ 1 := by
    haveI : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by rw [hK_card]; norm_num)
    obtain ⟨⟨σ, hσ⟩, hne⟩ := exists_ne (1 : K)
    exact ⟨σ, hσ, fun h1 => hne (Subtype.ext h1)⟩
  obtain ⟨σ, hσK, hσne⟩ := hσ_ex
  have hK_eq : ∀ x ∈ K, x = 1 ∨ x = σ := by
    intro x hxK
    by_contra hne
    push Not at hne
    let S : Finset (Equiv.Perm (Fin 3)) := {1, σ, x}
    have hcard3 : S.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne.2.symm]
      · simp [hσne.symm, hne.1.symm]
    have hle : S.card ≤ Nat.card K := by
      classical
      letI : Fintype K := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card]
      let f : S → K := fun y => ⟨y.1, by
        have hy := y.2
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy1 | hy2 | hy3
        · rw [hy1]; exact K.one_mem
        · rw [hy2]; exact hσK
        · rw [hy3]; exact hxK⟩
      have hfinj : Function.Injective f := fun a b hab => by
        exact Subtype.ext (show a.1 = b.1 from congrArg (fun z : K => z.1) hab)
      simpa using Fintype.card_le_of_injective f hfinj
    omega
  have hcent : ∀ τ : Equiv.Perm (Fin 3), τ * σ * τ⁻¹ = σ := by
    intro τ
    have hconj : τ * σ * τ⁻¹ ∈ K := hK_norm.conj_mem σ hσK τ
    rcases hK_eq _ hconj with h1 | hσ'
    · exfalso
      apply hσne
      calc σ = τ⁻¹ * (τ * σ * τ⁻¹) * τ := by group
        _ = τ⁻¹ * 1 * τ := by rw [h1]
        _ = 1 := by group
    · exact hσ'
  exact hσne (S3_center_trivial σ hcent)
