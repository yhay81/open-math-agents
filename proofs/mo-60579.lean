import OMAStatements.S_mo_60579
import Mathlib

namespace OMA.S_mo_60579_Proof

open Finset OMA.S_mo_60579

private lemma prod_equivariant {K H E G : Type} [Field K] [AddCommGroup H] [Module K H]
    [AddCommMonoid E] [HasAntidiagonal E] [Group G] [DistribMulAction G E]
    (ρ : Representation K G H) (D : QuantumSystem K H E)
    (hp : ∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b)
    (hi : ∀ g β a b c, D.inv (g • β) (ρ g a) (ρ g b) (ρ g c) = D.inv β a b c)
    (g : G) (β : E) (a b : H) :
    ρ g (D.prod β a b) = D.prod (g • β) (ρ g a) (ρ g b) := by
  apply sub_eq_zero.mp
  apply D.pairing_nondeg
  intro c
  rw [map_sub, LinearMap.sub_apply, D.pairing_prod]
  have h1 : D.pairing (ρ g (D.prod β a b)) c = D.pairing (D.prod β a b) (ρ g⁻¹ c) := by
    have := hp g (D.prod β a b) (ρ g⁻¹ c)
    have hinv : ρ g (ρ g⁻¹ c) = c := by
      change (ρ g * ρ g⁻¹) c = c
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rwa [hinv] at this
  rw [h1, D.pairing_prod, ← hi g β a b (ρ g⁻¹ c)]
  have hinv : ρ g (ρ g⁻¹ c) = c := by
    change (ρ g * ρ g⁻¹) c = c
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  rw [hinv, sub_self]

private lemma sum_fiber_eq_of_add {K H E E' : Type} [Field K] [AddCommGroup H] [Module K H]
    [AddCommMonoid E] [HasAntidiagonal E] [AddCommMonoid E'] [HasAntidiagonal E']
    (π : E →+ E') (hfin : ∀ β' : E', {β : E | π β = β'}.Finite)
    (F : E → E → H) (β' : E') :
    ∑ x ∈ antidiagonal β', ∑ β1 ∈ (hfin x.1).toFinset, ∑ β2 ∈ (hfin x.2).toFinset, F β1 β2 =
      ∑ β ∈ (hfin β').toFinset, ∑ y ∈ antidiagonal β, F y.1 y.2 := by
  classical
  let sL := (antidiagonal β').sigma fun x => (hfin x.1).toFinset ×ˢ (hfin x.2).toFinset
  let sR := (hfin β').toFinset.sigma fun β => antidiagonal β
  have hL : ∑ x ∈ antidiagonal β', ∑ β1 ∈ (hfin x.1).toFinset, ∑ β2 ∈ (hfin x.2).toFinset, F β1 β2 =
      ∑ p ∈ sL, F p.2.1 p.2.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_product]
  have hR : ∑ β ∈ (hfin β').toFinset, ∑ y ∈ antidiagonal β, F y.1 y.2 =
      ∑ q ∈ sR, F q.2.1 q.2.2 := by
    rw [Finset.sum_sigma]
  rw [hL, hR]
  refine Finset.sum_nbij (fun p => ⟨p.2.1 + p.2.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x1, x2⟩, ⟨b1, b2⟩⟩ hp
    dsimp only [sL, sR] at hp ⊢
    rw [Finset.mem_sigma, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨by rw [map_add, hp.2.1, hp.2.2, hp.1], by simp⟩
  · rintro ⟨⟨x1, x2⟩, ⟨b1, b2⟩⟩ hp1 ⟨⟨y1, y2⟩, ⟨c1, c2⟩⟩ hp2 heq
    dsimp only at heq
    have hprod_eq : (b1, b2) = (c1, c2) := congr_arg Sigma.snd heq
    have hb : b1 = c1 := congr_arg Prod.fst hprod_eq
    have hc : b2 = c2 := congr_arg Prod.snd hprod_eq
    subst hb hc
    dsimp only [sL] at hp1 hp2
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hp1 hp2
    have hx1 : x1 = y1 := hp1.2.1.symm.trans hp2.2.1
    have hx2 : x2 = y2 := hp1.2.2.symm.trans hp2.2.2
    subst hx1 hx2; rfl
  · rintro ⟨β, ⟨b1, b2⟩⟩ hq
    dsimp only [sR] at hq
    rw [Finset.mem_coe, Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Finset.HasAntidiagonal.mem_antidiagonal] at hq
    refine ⟨⟨(π b1, π b2), (b1, b2)⟩, ?_, ?_⟩
    · dsimp only [sL]
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, Set.mem_ofPred_eq, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by rw [← map_add, hq.2, hq.1], rfl, rfl⟩
    · dsimp only
      have hβ : b1 + b2 = β := hq.2
      subst hβ; rfl
  · intro _ _; rfl

end OMA.S_mo_60579_Proof

open OMA.S_mo_60579 OMA.S_mo_60579_Proof Finset

theorem OMA.solution : type_of% @OMA.S_mo_60579.main := by
  intro K H E E' G _ _ _ _ _ _ _ _ _ _ _ ρ D π hfin h1 hp hi hπg hπ0
  have hcG : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg_mem : ∀ x : H, (∑ g : G, ρ g x) ∈ ρ.invariants := by
    intro x g
    rw [map_sum]
    refine Finset.sum_nbij (fun h => g * h) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel h)
      (fun h _ => ⟨g⁻¹ * h, Finset.mem_univ _, mul_inv_cancel_left g h⟩)
      (fun h _ => ?_)
    change (ρ g * ρ h) x = ρ (g * h) x
    rw [map_mul]
  have hpair_inv : ∀ (a : ρ.invariants),
      (∀ b : ρ.invariants, D.pairing a b = 0) → a = 0 := by
    intro a ha
    ext
    apply D.pairing_nondeg
    intro c
    let b : ρ.invariants := ⟨∑ g : G, ρ g c, havg_mem c⟩
    have hb0 : D.pairing a b = 0 := ha b
    change D.pairing a (∑ g : G, ρ g c) = 0 at hb0
    rw [map_sum] at hb0
    have hterm : ∀ g : G, D.pairing a (ρ g c) = D.pairing a c := by
      intro g
      have := hp g⁻¹ a (ρ g c)
      have hga : ρ g⁻¹ (a : H) = (a : H) := a.2 g⁻¹
      have hgc : ρ g⁻¹ (ρ g c) = c := by
        change (ρ g⁻¹ * ρ g) c = c
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hga, hgc] at this
      exact this.symm
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb0
    exact (mul_eq_zero.mp hb0).resolve_left hcG
  have hprod_eq : ∀ (D' : QuantumSystem K ρ.invariants E'),
      (∀ a b : ρ.invariants, D'.pairing a b = (Fintype.card G : K)⁻¹ * D.pairing a b) →
      (∀ (β' : E') (a b c : ρ.invariants),
        D'.inv β' a b c = (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β a b c) →
      ∀ (β' : E') (a b : ρ.invariants), (D'.prod β' a b : H) = ∑ β ∈ (hfin β').toFinset, D.prod β a b := by
    intro D' hpd hid β' a b
    have hmem : (∑ β ∈ (hfin β').toFinset, D.prod β a b) ∈ ρ.invariants := by
      intro g
      rw [map_sum]
      refine Finset.sum_nbij (fun β => g • β) ?_ ?_ ?_ ?_
      · intro β hβ
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hβ ⊢
        rw [hπg, hβ]
      · intro b1 _ b2 _ h; exact smul_left_cancel g h
      · intro β hβ
        rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hβ
        refine ⟨g⁻¹ • β, ?_, smul_inv_smul g β⟩
        rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hπg, hβ]
      · intro β _
        rw [prod_equivariant ρ D hp hi g β a b, a.2 g, b.2 g]
    let s : ρ.invariants := ⟨∑ β ∈ (hfin β').toFinset, D.prod β a b, hmem⟩
    suffices h : D'.prod β' a b = s from congr_arg Subtype.val h
    apply sub_eq_zero.mp
    apply hpair_inv
    intro c
    have h1 := D'.pairing_prod β' a b c
    rw [hpd] at h1
    have h2 : (Fintype.card G : K)⁻¹ * D.pairing (D'.prod β' a b) c =
        (Fintype.card G : K)⁻¹ * D.pairing s c := by
      rw [h1, hid]
      congr 1
      change ∑ β ∈ (hfin β').toFinset, D.inv β a b c =
        D.pairing (∑ β ∈ (hfin β').toFinset, D.prod β a b) c
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun β _ => (D.pairing_prod β a b c).symm
    have h3 : D.pairing (D'.prod β' a b) c = D.pairing s c := mul_left_cancel₀ (inv_ne_zero hcG) h2
    rw [show ((D'.prod β' a b - s : ρ.invariants) : H) = (D'.prod β' a b : H) - (s : H) from rfl,
        map_sub, LinearMap.sub_apply, h3, sub_self]
  have hfib0 : (hfin 0).toFinset = {0} := by
    ext β
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    exact ⟨hπ0 β, fun h => h ▸ map_zero π⟩
  have hprod_mem : ∀ (β' : E') (a b : ρ.invariants),
      (∑ β ∈ (hfin β').toFinset, D.prod β a b) ∈ ρ.invariants := by
    intro β' a b g
    rw [map_sum]
    refine Finset.sum_nbij (fun β => g • β) ?_ ?_ ?_ ?_
    · intro β hβ
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hβ ⊢
      rw [hπg, hβ]
    · intro b1 _ b2 _ h; exact smul_left_cancel g h
    · intro β hβ
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hβ
      refine ⟨g⁻¹ • β, ?_, smul_inv_smul g β⟩
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hπg, hβ]
    · intro β _
      rw [prod_equivariant ρ D hp hi g β a b, a.2 g, b.2 g]
  let mkPair : ρ.invariants →ₗ[K] ρ.invariants →ₗ[K] K :=
    LinearMap.mk₂ K (fun a b => (Fintype.card G : K)⁻¹ * D.pairing a b)
      (fun a₁ a₂ b => by simp [map_add, mul_add])
      (fun c a b => by simp [map_smul, mul_left_comm])
      (fun a b₁ b₂ => by simp [map_add, mul_add])
      (fun c a b => by simp [map_smul, mul_left_comm])
  let mkInv : E' → ρ.invariants →ₗ[K] ρ.invariants →ₗ[K] ρ.invariants →ₗ[K] K := fun β' =>
    { toFun := fun a => LinearMap.mk₂ K
        (fun b c => (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β a b c)
        (fun b₁ b₂ c => by simp [map_add, Finset.sum_add_distrib, mul_add])
        (fun r b c => by simp [map_smul, ← Finset.mul_sum, mul_left_comm])
        (fun b c₁ c₂ => by simp [map_add, Finset.sum_add_distrib, mul_add])
        (fun r b c => by simp [map_smul, ← Finset.mul_sum, mul_left_comm])
      map_add' := fun a₁ a₂ => by
        ext b c
        simp [map_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r a => by
        ext b c
        simp [map_smul, ← Finset.mul_sum, mul_left_comm] }
  let mkProd : E' → ρ.invariants →ₗ[K] ρ.invariants →ₗ[K] ρ.invariants := fun β' =>
    LinearMap.mk₂ K
      (fun a b => ⟨∑ β ∈ (hfin β').toFinset, D.prod β a b, hprod_mem β' a b⟩)
      (fun a₁ a₂ b => by ext; simp [map_add, Finset.sum_add_distrib])
      (fun r a b => by ext; simp [map_smul, Finset.smul_sum])
      (fun a b₁ b₂ => by ext; simp [map_add, Finset.sum_add_distrib])
      (fun r a b => by ext; simp [map_smul, Finset.smul_sum])
  let D0 : QuantumSystem K ρ.invariants E' := {
    pairing := mkPair
    inv := mkInv
    prod := mkProd
    one := ⟨D.one, h1⟩
    pairing_symm := fun a b => by simp [mkPair, D.pairing_symm]
    pairing_nondeg := fun a ha => hpair_inv a fun b => by
      have := ha b
      change (Fintype.card G : K)⁻¹ * D.pairing a b = 0 at this
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hcG)
    inv_swap_left := fun β' a b c => by
      change (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β a b c =
        (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β b a c
      congr 1; exact Finset.sum_congr rfl fun β _ => D.inv_swap_left β a b c
    inv_swap_right := fun β' a b c => by
      change (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β a b c =
        (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β a c b
      congr 1; exact Finset.sum_congr rfl fun β _ => D.inv_swap_right β a b c
    pairing_prod := fun β' a b c => by
      change (Fintype.card G : K)⁻¹ * D.pairing (∑ β ∈ (hfin β').toFinset, D.prod β a b) c =
        (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β a b c
      congr 1
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun β _ => D.pairing_prod β a b c
    one_prod := fun a => by
      ext
      change ∑ β ∈ (hfin 0).toFinset, D.prod β D.one a = (a : H)
      rw [hfib0, Finset.sum_singleton, D.one_prod]
    one_prod_pos := fun β' a hβ' => by
      ext
      change ∑ β ∈ (hfin β').toFinset, D.prod β D.one a = 0
      refine Finset.sum_eq_zero fun β hβ => ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hβ
      exact D.one_prod_pos β a (fun h0 => hβ' (by rw [← hβ, h0, map_zero]))
    assoc := fun β' a b c => by
      apply Subtype.ext
      have hcoe : ∀ (f : E' × E' → ρ.invariants),
          ((∑ x ∈ antidiagonal β', f x : ρ.invariants) : H) = ∑ x ∈ antidiagonal β', (f x : H) :=
        fun f => map_sum ρ.invariants.subtype f _
      change ((∑ x ∈ antidiagonal β', mkProd x.2 (mkProd x.1 a b) c : ρ.invariants) : H) =
        ((∑ x ∈ antidiagonal β', mkProd x.1 a (mkProd x.2 b c) : ρ.invariants) : H)
      rw [hcoe, hcoe]
      change ∑ x ∈ antidiagonal β',
          ∑ β2 ∈ (hfin x.2).toFinset, D.prod β2 (∑ β1 ∈ (hfin x.1).toFinset, D.prod β1 a b) c =
        ∑ x ∈ antidiagonal β',
          ∑ β1 ∈ (hfin x.1).toFinset, D.prod β1 a (∑ β2 ∈ (hfin x.2).toFinset, D.prod β2 b c)
      have hL : ∀ x : E' × E',
          ∑ β2 ∈ (hfin x.2).toFinset, D.prod β2 (∑ β1 ∈ (hfin x.1).toFinset, D.prod β1 a b) c =
          ∑ β1 ∈ (hfin x.1).toFinset, ∑ β2 ∈ (hfin x.2).toFinset, D.prod β2 (D.prod β1 a b) c := by
        intro x
        simp_rw [map_sum, LinearMap.sum_apply]
        exact Finset.sum_comm
      have hR : ∀ x : E' × E',
          ∑ β1 ∈ (hfin x.1).toFinset, D.prod β1 a (∑ β2 ∈ (hfin x.2).toFinset, D.prod β2 b c) =
          ∑ β1 ∈ (hfin x.1).toFinset, ∑ β2 ∈ (hfin x.2).toFinset, D.prod β1 a (D.prod β2 b c) := by
        intro x
        exact Finset.sum_congr rfl fun β1 _ => map_sum (D.prod β1 a) _ _
      simp_rw [hL, hR]
      rw [sum_fiber_eq_of_add (K := K) π hfin (fun b1 b2 => D.prod b2 (D.prod b1 a b) c) β',
          sum_fiber_eq_of_add (K := K) π hfin (fun b1 b2 => D.prod b1 a (D.prod b2 b c)) β']
      exact Finset.sum_congr rfl fun β _ => D.assoc β a b c
  }
  refine ⟨⟨D0, ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_⟩, ?_⟩
  · rintro D' ⟨ho', hp', hi'⟩
    have hpr' := hprod_eq D' hp' hi'
    have hpe : D'.pairing = D0.pairing := by ext a b; exact hp' a b
    have hie : D'.inv = D0.inv := by ext β' a b c; exact hi' β' a b c
    have hpre : D'.prod = D0.prod := by ext β' a b; exact hpr' β' a b
    have hoe : D'.one = D0.one := Subtype.ext ho'
    rcases D' with ⟨p1, i1, pr1, o1, _, _, _, _, _, _, _, _⟩
    change p1 = mkPair at hpe
    change i1 = mkInv at hie
    change pr1 = mkProd at hpre
    change o1 = ⟨D.one, h1⟩ at hoe
    subst hpe hie hpre hoe
    rfl
  · intro D' hp' hi'
    have hpr' := hprod_eq D' hp' hi'
    refine ⟨hpr', fun a b => ?_⟩
    rw [hpr' 0 a b, hfib0, Finset.sum_singleton]
