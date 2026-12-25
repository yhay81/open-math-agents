import OMAStatements.S_mo_424596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424596.main := by
  intro G R _ _ _ u hu
  have hinv_mem : ∀ (M : Type) [AddCommGroup M] [Module R M] [DistribMulAction G M]
      [SMulCommClass G R M] (m : M),
      OMA.S_mo_424596.reynolds G R M u m ∈ OMA.S_mo_424596.invariantsSubmodule G R M := by
    intro M _ _ _ _ m h
    change h • ((↑u⁻¹ : R) • ∑ g : G, g • m) = (↑u⁻¹ : R) • ∑ g : G, g • m
    rw [smul_comm, Finset.smul_sum]
    congr 1
    calc ∑ g : G, h • (g • m)
        = ∑ g : G, (h * g) • m := Finset.sum_congr rfl fun g _ => (mul_smul h g m).symm
      _ = ∑ g : G, g • m := Equiv.sum_comp (Equiv.mulLeft h) (fun g => g • m)
  have hinv_fix : ∀ (M : Type) [AddCommGroup M] [Module R M] [DistribMulAction G M]
      [SMulCommClass G R M] (m : M),
      m ∈ OMA.S_mo_424596.invariantsSubmodule G R M → OMA.S_mo_424596.reynolds G R M u m = m := by
    intro M _ _ _ _ m hm
    change (↑u⁻¹ : R) • ∑ g : G, g • m = m
    have hsum : ∑ g : G, g • m = (u : R) • m := by
      calc ∑ g : G, g • m
          = ∑ _ : G, m := Finset.sum_congr rfl fun g _ => hm g
        _ = Fintype.card G • m := by simp
        _ = (Fintype.card G : R) • m := (Nat.cast_smul_eq_nsmul R _ m).symm
        _ = (u : R) • m := by rw [hu]
    rw [hsum, smul_smul, Units.inv_mul, one_smul]
  constructor
  · intro M _ _ _ _
    dsimp only
    let ρ := OMA.S_mo_424596.reynolds G R M u
    have h1 := hinv_mem M
    have h2 := hinv_fix M
    have h3 : ∀ m : M, ρ (ρ m) = ρ m := fun m => h2 (ρ m) (h1 m)
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · constructor
      · rw [Submodule.disjoint_def]
        intro m hm hker
        rw [← h2 m hm]
        exact hker
      · rw [codisjoint_iff]
        ext m
        simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
        refine ⟨ρ m, h1 m, m - ρ m, ?_, add_sub_cancel _ _⟩
        change ρ (m - ρ m) = 0
        rw [map_sub, h3 m, sub_self]
    · intro c hc
      refine ⟨-((↑u⁻¹ : R) • ∑ h : G, c h), fun g => ?_⟩
      rw [smul_neg, smul_comm, Finset.smul_sum]
      have hsum : ∑ h : G, g • c h = (∑ h : G, c h) - (u : R) • c g := by
        have hstep : ∀ h : G, g • c h = c (g * h) - c g := fun h => by
          rw [hc g h]; abel
        calc ∑ h : G, g • c h
            = ∑ h : G, (c (g * h) - c g) := Finset.sum_congr rfl fun h _ => hstep h
          _ = (∑ h : G, c (g * h)) - ∑ _ : G, c g :=
              Finset.sum_sub_distrib (fun h : G => c (g * h)) (fun _ : G => c g)
          _ = (∑ h : G, c h) - Fintype.card G • c g := by
              have hcomp : (∑ h : G, c (g * h)) = ∑ h : G, c h :=
                Equiv.sum_comp (Equiv.mulLeft g) c
              rw [hcomp]
              simp
          _ = (∑ h : G, c h) - (u : R) • c g := by
              rw [← Nat.cast_smul_eq_nsmul R, hu]
      rw [hsum, smul_sub, smul_smul, Units.inv_mul, one_smul]
      abel
  · intro A B C _ _ _ _ _ _ _ _ _ _ _ _ i p hi hp _ hsurj hexact
    have hcomm_rey : ∀ {X Y : Type} [AddCommGroup X] [Module R X] [DistribMulAction G X]
        [SMulCommClass G R X] [AddCommGroup Y] [Module R Y] [DistribMulAction G Y]
        [SMulCommClass G R Y] (f : X →ₗ[R] Y) (_hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (x : X),
        f (OMA.S_mo_424596.reynolds G R X u x) = OMA.S_mo_424596.reynolds G R Y u (f x) := by
      intro X Y _ _ _ _ _ _ _ _ f hf x
      change f ((↑u⁻¹ : R) • ∑ g : G, g • x) = (↑u⁻¹ : R) • ∑ g : G, g • f x
      rw [map_smul, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun g _ => hf g x
    constructor
    · intro c hc
      obtain ⟨b, rfl⟩ := hsurj c
      refine ⟨OMA.S_mo_424596.reynolds G R B u b, hinv_mem B b, ?_⟩
      rw [hcomm_rey p hp b, hinv_fix C (p b) hc]
    · intro b hb hpb
      have hb_range : b ∈ LinearMap.range i := by
        rw [← hexact]; exact hpb
      obtain ⟨a, rfl⟩ := hb_range
      refine ⟨OMA.S_mo_424596.reynolds G R A u a, hinv_mem A a, ?_⟩
      rw [hcomm_rey i hi a, hinv_fix B (i a) hb]
