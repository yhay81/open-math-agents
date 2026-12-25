import OMAStatements.S_mo_268273
import Mathlib

open OMA.S_mo_268273

private noncomputable def h1EquivAb.{u} (G : Type u) [Group G] :
    H1 G ≃+ Additive (Abelianization G) := by
  let toAbLin : (G →₀ ℤ) →ₗ[ℤ] Additive (Abelianization G) :=
    Finsupp.linearCombination ℤ (fun g : G => Additive.ofMul (Abelianization.of g))
  have hB1_le : B1 G ≤ toAbLin.toAddMonoidHom.ker := by
    rintro x ⟨y, rfl⟩
    change toAbLin (barD2 G y) = 0
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | single p r =>
      simp only [barD2, Finsupp.linearCombination_single, map_smul, map_add, map_sub, toAbLin, one_smul]
      have hmul : Additive.ofMul (Abelianization.of (p.1 * p.2)) =
          Additive.ofMul (Abelianization.of p.1) + Additive.ofMul (Abelianization.of p.2) := by
        rw [map_mul]; rfl
      rw [hmul, show Additive.ofMul (Abelianization.of p.2) -
        (Additive.ofMul (Abelianization.of p.1) + Additive.ofMul (Abelianization.of p.2)) +
        Additive.ofMul (Abelianization.of p.1) = 0 by abel, smul_zero]
  let fwd : H1 G →+ Additive (Abelianization G) :=
    QuotientAddGroup.lift (B1 G) toAbLin.toAddMonoidHom hB1_le
  have hrel_mul : ∀ g h : G,
      (QuotientAddGroup.mk (Finsupp.single (g * h) (1 : ℤ)) : H1 G) =
        QuotientAddGroup.mk (Finsupp.single g 1) + QuotientAddGroup.mk (Finsupp.single h 1) := by
    intro g h
    symm
    change QuotientAddGroup.mk (Finsupp.single g 1 + Finsupp.single h 1) =
      QuotientAddGroup.mk (Finsupp.single (g * h) 1)
    rw [QuotientAddGroup.eq]
    refine ⟨-(Finsupp.single (g, h) (1 : ℤ)), ?_⟩
    simp only [barD2, map_neg, Finsupp.linearCombination_single, one_smul]
    abel
  let rawInv : G →* Multiplicative (H1 G) :=
    { toFun := fun g => Multiplicative.ofAdd (QuotientAddGroup.mk (Finsupp.single g 1))
      map_one' := by
        change Multiplicative.ofAdd (QuotientAddGroup.mk (Finsupp.single (1 : G) (1 : ℤ)) : H1 G) = 1
        rw [show (1 : Multiplicative (H1 G)) = Multiplicative.ofAdd 0 from rfl]
        apply congrArg Multiplicative.ofAdd
        apply (QuotientAddGroup.eq_zero_iff _).mpr
        refine ⟨Finsupp.single (1, 1) (1 : ℤ), ?_⟩
        simp [barD2]
      map_mul' := fun g h => by
        change Multiplicative.ofAdd (QuotientAddGroup.mk (Finsupp.single (g * h) 1) : H1 G) =
          Multiplicative.ofAdd (QuotientAddGroup.mk (Finsupp.single g 1) + QuotientAddGroup.mk (Finsupp.single h 1))
        exact congrArg Multiplicative.ofAdd (hrel_mul g h) }
  let invMul : Abelianization G →* Multiplicative (H1 G) :=
    Abelianization.lift rawInv
  let inv : Additive (Abelianization G) →+ H1 G :=
    { toFun := fun a => Multiplicative.toAdd (invMul (Additive.toMul a))
      map_zero' := by change Multiplicative.toAdd (invMul 1) = 0; simp
      map_add' := fun a b => by
        change Multiplicative.toAdd (invMul (Additive.toMul a * Additive.toMul b)) = _
        rw [map_mul]; rfl }
  exact {
    toFun := fwd
    invFun := inv
    left_inv := fun q => by
      induction q using QuotientAddGroup.induction_on with | _ x =>
      induction x using Finsupp.induction_linear with
      | zero => simp [fwd, inv]
      | add f g hf hg =>
        change inv (fwd (QuotientAddGroup.mk f + QuotientAddGroup.mk g)) =
          QuotientAddGroup.mk f + QuotientAddGroup.mk g
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) hf hg
      | single g r =>
        have hfwd : fwd (QuotientAddGroup.mk (Finsupp.single g r)) =
            r • Additive.ofMul (Abelianization.of g) := by
          simp [fwd, toAbLin]
        rw [hfwd, map_zsmul]
        change r • QuotientAddGroup.mk (Finsupp.single g 1) =
          QuotientAddGroup.mk (Finsupp.single g r)
        rw [← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    right_inv := fun a => by
      rcases (QuotientGroup.mk_surjective (Additive.toMul a)) with ⟨g, hg⟩
      have ha : a = Additive.ofMul (Abelianization.of g) :=
        congrArg Additive.ofMul hg.symm
      rw [ha]
      change fwd (inv (Additive.ofMul (Abelianization.of g))) =
        Additive.ofMul (Abelianization.of g)
      simp [fwd, inv, invMul, rawInv, toAbLin]
    map_add' := fwd.map_add' }

theorem OMA.solution : type_of% @OMA.S_mo_268273.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _
    exact ⟨h1EquivAb G⟩
  · intro G _ _ x
    let e := h1EquivAb G
    apply e.injective
    rw [map_nsmul, map_zero]
    have hpow : (Additive.toMul (e x)) ^ Nat.card G = 1 := by
      have hsurj : Function.Surjective (Abelianization.of : G → Abelianization G) :=
        QuotientGroup.mk_surjective
      rcases hsurj (Additive.toMul (e x)) with ⟨g, hg⟩
      have := Fintype.ofFinite G
      rw [← hg, ← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
    exact congrArg Additive.ofMul hpow
  · intro m hm
    let e1 := h1EquivAb (Multiplicative (ZMod m))
    let e2 : Multiplicative (ZMod m) ≃* Abelianization (Multiplicative (ZMod m)) :=
      { toFun := Abelianization.of
        invFun := Abelianization.lift (MonoidHom.id _)
        left_inv := fun _ => rfl
        right_inv := fun a => by
          rcases (QuotientGroup.mk_surjective a) with ⟨g, rfl⟩
          rfl
        map_mul' := map_mul _ }
    exact ⟨e1.trans e2.symm.toAdditive⟩
  · let G := Multiplicative (ZMod 2) × Multiplicative ℤ
    let e1 := h1EquivAb G
    let e2 : G ≃* Abelianization G :=
      { toFun := Abelianization.of
        invFun := Abelianization.lift (MonoidHom.id _)
        left_inv := fun _ => rfl
        right_inv := fun a => by
          rcases (QuotientGroup.mk_surjective a) with ⟨g, rfl⟩
          rfl
        map_mul' := map_mul _ }
    let e : H1 G ≃+ (ZMod 2 × ℤ) := e1.trans e2.symm.toAdditive
    refine ⟨?_, e.symm (1, 0), ?_, ?_⟩
    · have : Infinite (ZMod 2 × ℤ) := Infinite.of_injective (fun n : ℤ => ((0 : ZMod 2), n))
        (fun _ _ h => congrArg Prod.snd h)
      exact e.toEquiv.infinite_iff.mpr this
    · intro h0
      have := congrArg e h0
      rw [e.apply_symm_apply, map_zero] at this
      have h10 : (1 : ZMod 2) = 0 := congrArg Prod.fst this
      exact absurd h10 (by decide)
    · apply e.injective
      rw [map_nsmul, e.apply_symm_apply, map_zero]
      ext
      · change (2 : ℕ) • (1 : ZMod 2) = 0; decide
      · change (2 : ℕ) • (0 : ℤ) = 0; simp
