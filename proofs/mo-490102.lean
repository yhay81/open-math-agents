import OMAStatements.S_mo_490102

open OMA.S_mo_490102

theorem OMA.solution : type_of% @OMA.S_mo_490102.main := by
  intro r B _ θ R _ hker
  set S : Set (FreeGroup (Fin r) × FreeGroup (Fin r)) :=
    Set.range (fun i : Fin r => (FreeGroup.of i, FreeGroup.of i)) ∪
      (fun w : FreeGroup (Fin r) => ((1 : FreeGroup (Fin r)), w)) '' R
  set K : Subgroup (FreeGroup (Fin r) × FreeGroup (Fin r)) := Subgroup.closure S
  apply le_antisymm
  · have hdiag : ∀ u : FreeGroup (Fin r), (u, u) ∈ K := by
      intro u
      induction u using FreeGroup.induction_on with
      | C1 => exact K.one_mem
      | of i =>
        exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
      | inv_of i =>
        exact K.inv_mem (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))
      | mul x y hx hy =>
        exact K.mul_mem hx hy
    have hker_mem : ∀ k ∈ θ.ker, ((1 : FreeGroup (Fin r)), k) ∈ K := by
      let L : Subgroup (FreeGroup (Fin r)) :=
        { carrier := {k | ((1 : FreeGroup (Fin r)), k) ∈ K}
          one_mem' := K.one_mem
          mul_mem' := fun {a b} ha hb => by
            simpa using K.mul_mem ha hb
          inv_mem' := fun {a} ha => by
            simpa using K.inv_mem ha }
      have hnorm : L.Normal := by
        refine ⟨fun a ha g => ?_⟩
        have h1 : (g, g) * ((1 : FreeGroup (Fin r)), a) * (g, g)⁻¹ ∈ K :=
          K.mul_mem (K.mul_mem (hdiag g) ha) (K.inv_mem (hdiag g))
        simpa [L, mul_assoc] using h1
      have hRL : R ⊆ L := fun w hw => Subgroup.subset_closure (Or.inr ⟨w, hw, rfl⟩)
      have hle : Subgroup.normalClosure R ≤ L :=
        Subgroup.normalClosure_le_normal hRL
      rw [← hker] at hle
      exact fun k hk => hle hk
    intro p hp
    have h1 : p.1⁻¹ * p.2 ∈ θ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      change (θ p.1)⁻¹ * θ p.2 = 1
      rw [hp, inv_mul_cancel]
    have hprod : (p.1, p.1) * ((1 : FreeGroup (Fin r)), p.1⁻¹ * p.2) = p := by
      ext <;> simp
    rw [← hprod]
    exact K.mul_mem (hdiag p.1) (hker_mem _ h1)
  · rw [Subgroup.closure_le]
    rintro p (⟨i, rfl⟩ | ⟨w, hw, rfl⟩)
    · rfl
    · change θ 1 = θ w
      have hwker : w ∈ θ.ker := hker ▸ Subgroup.subset_normalClosure hw
      rw [map_one, MonoidHom.mem_ker.mp hwker]
