import OMAStatements.S_mo_306743
import Mathlib

open scoped TensorProduct
open CategoryTheory OMA.S_mo_306743

universe u

private noncomputable def basisTenEquiv {k K : Type*} [Field k] [Field K] [Algebra k K]
    (V : Type*) [AddCommGroup V] [Module k V] :
    (K ⊗[k] V) ≃ₗ[k] (Module.Basis.ofVectorSpaceIndex k K →₀ V) := by
  let b := Module.Basis.ofVectorSpace k K
  let fwd : (K ⊗[k] V) →ₗ[k] (Module.Basis.ofVectorSpaceIndex k K →₀ V) :=
    TensorProduct.lift
      { toFun := fun α =>
          { toFun := fun v => (b.repr α).mapRange (fun c => c • v) (zero_smul k v)
            map_add' := fun v₁ v₂ => by ext i; simp [smul_add]
            map_smul' := fun r v => by ext i; simp [smul_comm _ r] }
        map_add' := fun α₁ α₂ => by ext v i; simp [map_add, add_smul]
        map_smul' := fun r α => by ext v i; simp [map_smul, mul_smul] }
  let inv : (Module.Basis.ofVectorSpaceIndex k K →₀ V) →ₗ[k] (K ⊗[k] V) :=
    Finsupp.lsum k fun i =>
      { toFun := fun v => b i ⊗ₜ[k] v
        map_add' := fun v₁ v₂ => TensorProduct.tmul_add (b i) v₁ v₂
        map_smul' := fun r v => TensorProduct.tmul_smul r (b i) v }
  exact LinearEquiv.ofLinearMap fwd inv
    (by
      apply Finsupp.lhom_ext; intro i v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, inv, Finsupp.lsum_single,
        TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, b.repr_self,
        Finsupp.mapRange_single, one_smul])
    (by
      apply TensorProduct.ext'; intro α v
      change ((b.repr α).mapRange (fun c => c • v) (zero_smul k v)).sum (fun i w => b i ⊗ₜ[k] w) = α ⊗ₜ[k] v
      rw [Finsupp.sum_mapRange_index (by intro _; simp [TensorProduct.tmul_zero])]
      have hsum : ∀ (f : Module.Basis.ofVectorSpaceIndex k K →₀ k),
          f.sum (fun i c => b i ⊗ₜ[k] (c • v)) = (f.sum fun i c => c • b i) ⊗ₜ[k] v := by
        intro f
        induction f using Finsupp.induction_linear with
        | zero => simp [Finsupp.sum_zero_index]
        | add f₁ f₂ h₁ h₂ =>
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul, TensorProduct.tmul_add]),
              Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _),
              TensorProduct.add_tmul, h₁, h₂]
        | single i c =>
          simp [Finsupp.sum_single_index, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [hsum]
      exact congrArg (· ⊗ₜ[k] v) (b.linearCombination_repr α))

private theorem basisTenEquiv_tmul {k K : Type*} [Field k] [Field K] [Algebra k K]
    {V : Type*} [AddCommGroup V] [Module k V] (α : K) (v : V) :
    basisTenEquiv (k := k) (K := K) V (α ⊗ₜ[k] v) =
      ((Module.Basis.ofVectorSpace k K).repr α).mapRange (fun c => c • v) (zero_smul k v) := rfl

private theorem basisTenEquiv_baseChange {k K : Type*} [Field k] [Field K] [Algebra k K]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (g : V →ₗ[k] W) (x : K ⊗[k] V) :
    basisTenEquiv (k := k) (K := K) W (LinearMap.baseChange K g x) =
      (basisTenEquiv (k := k) (K := K) V x).mapRange g g.map_zero := by
  induction x using TensorProduct.induction_on with
  | zero => simp [map_zero]
  | tmul α v =>
    ext i
    simp [LinearMap.baseChange_tmul, basisTenEquiv_tmul, map_smul]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, Finsupp.mapRange_add g.map_add, ha, hb]

private theorem basisTenEquiv_symm_single {k K : Type*} [Field k] [Field K] [Algebra k K]
    {V : Type*} [AddCommGroup V] [Module k V]
    (i : Module.Basis.ofVectorSpaceIndex k K) (v : V) :
    (basisTenEquiv (k := k) (K := K) V).symm (Finsupp.single i v) =
      (Module.Basis.ofVectorSpace k K i) ⊗ₜ[k] v := by
  simp [basisTenEquiv]

private theorem prevD_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    (C : CochainCat k) (n : ℤ) (x : K ⊗[k] C.V (n - 1)) :
    prevD (baseChange K C) n x = LinearMap.baseChange K (prevD C n) x := by
  have haux : ∀ (m : ℤ) (h : m + 1 = n) (u : K ⊗[k] C.V m),
      (ModuleCat.homEquiv (eqToHom (congrArg (baseChange K C).V h))) (LinearMap.baseChange K (C.d m) u) =
      LinearMap.baseChange K ((ModuleCat.homEquiv (eqToHom (congrArg C.V h))).comp (C.d m)) u := by
    intro m h u; subst h; rfl
  exact haux (n - 1) (by omega) x

private noncomputable def cohomBC {k K : Type u} [Field k] [Field K] [Algebra k K]
    (C : CochainCat k) (n : ℤ) :
    { e : HGrp (baseChange K C) n ≃ₗ[K] (K ⊗[k] HGrp C n) //
      ∀ (α : K) (z : ZSub C n),
        e (Submodule.Quotient.mk ⟨α ⊗ₜ[k] z.1, by exact (LinearMap.baseChange_tmul (A := K) (C.d n) α z.1).trans (by rw [show C.d n z.1 = 0 from z.2, TensorProduct.tmul_zero]; rfl)⟩) =
          α ⊗ₜ[k] Submodule.Quotient.mk z } := by
  let b := Module.Basis.ofVectorSpace k K
  let I := Module.Basis.ofVectorSpaceIndex k K
  let eC := basisTenEquiv (k := k) (K := K) (C.V n)
  let eP := basisTenEquiv (k := k) (K := K) (C.V (n - 1))
  let eH := basisTenEquiv (k := k) (K := K) (HGrp C n)
  have hmemZ : ∀ x : K ⊗[k] C.V n, x ∈ ZSub (baseChange K C) n ↔ ∀ i : I, eC x i ∈ ZSub C n := by
    intro x
    change LinearMap.baseChange K (C.d n) x = 0 ↔ _
    have h0 : LinearMap.baseChange K (C.d n) x = 0 ↔
        basisTenEquiv (k := k) (K := K) (C.V (n + 1)) (LinearMap.baseChange K (C.d n) x) = 0 :=
      (map_eq_zero_iff _ (basisTenEquiv _).injective).symm
    rw [h0, basisTenEquiv_baseChange, Finsupp.ext_iff]
    change (∀ i : I, C.d n (eC x i) = 0) ↔ ∀ i : I, eC x i ∈ ZSub C n
    exact forall_congr' fun _ => Iff.rfl
  let fwdZ : ZSub (baseChange K C) n →+ (I →₀ HGrp C n) :=
    { toFun := fun z =>
        let hz : ∀ i : I, eC z.1 i ∈ ZSub C n := (hmemZ z.1).mp z.2
        Finsupp.onFinset (eC z.1).support
          (fun i => Submodule.Quotient.mk ⟨eC z.1 i, hz i⟩)
          (fun i hi => by
            by_contra hnot
            apply hi
            have h0 : eC z.1 i = 0 := Finsupp.notMem_support_iff.mp hnot
            have : (⟨eC z.1 i, hz i⟩ : ZSub C n) = 0 := Subtype.ext h0
            rw [this, Submodule.Quotient.mk_zero])
      map_zero' := by
        ext i; change Submodule.Quotient.mk (p := BSub C n) ⟨eC 0 i, (hmemZ 0).mp (Submodule.zero_mem _) i⟩ = 0
        have : (⟨eC 0 i, (hmemZ 0).mp (Submodule.zero_mem _) i⟩ : ZSub C n) = 0 := Subtype.ext (by simp [map_zero])
        rw [this, Submodule.Quotient.mk_zero]
      map_add' := fun x y => by
        ext i
        change Submodule.Quotient.mk (p := BSub C n) ⟨eC (x.1 + y.1) i, (hmemZ _).mp (x + y).2 i⟩ =
          Submodule.Quotient.mk (p := BSub C n) ⟨eC x.1 i, (hmemZ _).mp x.2 i⟩ +
          Submodule.Quotient.mk (p := BSub C n) ⟨eC y.1 i, (hmemZ _).mp y.2 i⟩
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
        exact congrArg (fun u => u i) (eC.map_add x.1 y.1) }
  have hB_ker : ∀ z ∈ (BSub (baseChange K C) n).toAddSubgroup, fwdZ z = 0 := by
    intro z hz
    rcases hz with ⟨w, hw⟩
    change prevD (baseChange K C) n w = z.1 at hw
    have hw' : LinearMap.baseChange K (prevD C n) w = z.1 := (prevD_baseChange C n w).symm.trans hw
    ext i
    change Submodule.Quotient.mk (p := BSub C n) ⟨eC z.1 i, _⟩ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨eP w i, ?_⟩
    change prevD C n (eP w i) = eC z.1 i
    exact congrArg (fun u => u i) ((basisTenEquiv_baseChange (k := k) (K := K) (prevD C n) w).symm.trans (congrArg eC hw'))
  let fwd : HGrp (baseChange K C) n →+ (K ⊗[k] HGrp C n) :=
    eH.symm.toAddEquiv.toAddMonoidHom.comp (QuotientAddGroup.lift (BSub (baseChange K C) n).toAddSubgroup fwdZ hB_ker)
  letI : Module k (HGrp (baseChange K C) n) := Module.compHom _ (algebraMap k K)
  let invBaseMap : K → HGrp C n →ₗ[k] HGrp (baseChange K C) n := fun α =>
    Submodule.liftQ (BSub C n)
      { toFun := fun z => Submodule.Quotient.mk (p := BSub (baseChange K C) n)
          ⟨α ⊗ₜ[k] z.1, (LinearMap.baseChange_tmul (A := K) (C.d n) α z.1).trans (by rw [show C.d n z.1 = 0 from z.2, TensorProduct.tmul_zero]; rfl)⟩
        map_add' := fun x y => by
          rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (TensorProduct.tmul_add α x.1 y.1)
        map_smul' := fun r x => by
          change Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨α ⊗ₜ[k] (r • x.1), _⟩ =
            (algebraMap k K r) • Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨α ⊗ₜ[k] x.1, _⟩
          rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
          change α ⊗ₜ[k] (r • x.1) = (algebraMap k K r • α) ⊗ₜ[k] x.1
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul] }
      (by
        intro z hz
        rcases hz with ⟨w, hw⟩
        rw [LinearMap.mem_ker]; change Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨α ⊗ₜ[k] z.1, _⟩ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨α ⊗ₜ[k] w, ?_⟩
        change prevD (baseChange K C) n (α ⊗ₜ[k] w) = α ⊗ₜ[k] z.1
        exact (prevD_baseChange C n (α ⊗ₜ[k] w)).trans ((LinearMap.baseChange_tmul (prevD C n) α w).trans (congrArg (α ⊗ₜ[k] ·) hw)))
  let invBase : (K ⊗[k] HGrp C n) →ₗ[k] HGrp (baseChange K C) n :=
    TensorProduct.lift
      { toFun := invBaseMap
        map_add' := fun α β => LinearMap.ext fun q => by
          rcases Submodule.Quotient.mk_surjective (BSub C n) q with ⟨z, rfl⟩
          change Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨(α + β) ⊗ₜ[k] z.1, _⟩ =
            Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨α ⊗ₜ[k] z.1, _⟩ +
            Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨β ⊗ₜ[k] z.1, _⟩
          rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (TensorProduct.add_tmul α β z.1)
        map_smul' := fun r α => LinearMap.ext fun q => by
          rcases Submodule.Quotient.mk_surjective (BSub C n) q with ⟨z, rfl⟩
          change Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨(r • α) ⊗ₜ[k] z.1, _⟩ =
            (algebraMap k K r) • Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨α ⊗ₜ[k] z.1, _⟩
          rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
          change (r • α) ⊗ₜ[k] z.1 = (algebraMap k K r • α) ⊗ₜ[k] z.1
          rw [Algebra.smul_def, smul_eq_mul] }
  have hfwd_tmul : ∀ (α : K) (z : ZSub C n),
      fwd (Submodule.Quotient.mk ⟨α ⊗ₜ[k] z.1, (LinearMap.baseChange_tmul (A := K) (C.d n) α z.1).trans (by rw [show C.d n z.1 = 0 from z.2, TensorProduct.tmul_zero]; rfl)⟩) =
        α ⊗ₜ[k] Submodule.Quotient.mk z := by
    intro α z
    apply eH.injective
    dsimp only [fwd, AddMonoidHom.comp_apply]
    change eH (eH.symm (fwdZ ⟨α ⊗ₜ[k] z.1, _⟩)) = _
    rw [eH.apply_symm_apply]
    ext i
    change Submodule.Quotient.mk ⟨eC (α ⊗ₜ[k] z.1) i, _⟩ = eH (α ⊗ₜ[k] Submodule.Quotient.mk z) i
    simp [eC, eH, basisTenEquiv_tmul]
    exact Submodule.Quotient.mk_smul (BSub C n) ((b.repr α) i) z
  have hright : ∀ y : K ⊗[k] HGrp C n, fwd (invBase y) = y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul α q =>
      refine Submodule.Quotient.induction_on _ q fun z => ?_
      exact hfwd_tmul α z
  have hleft : ∀ x : HGrp (baseChange K C) n, invBase (fwd x) = x := by
    intro x
    refine Submodule.Quotient.induction_on _ x fun z => ?_
    have hz : ∀ i : I, eC z.1 i ∈ ZSub C n := (hmemZ z.1).mp z.2
    have hq_sum : fwd (Submodule.Quotient.mk z) =
        ∑ i ∈ (eC z.1).support, b i ⊗ₜ[k] Submodule.Quotient.mk (p := BSub C n) ⟨eC z.1 i, hz i⟩ := by
      dsimp only [fwd, AddMonoidHom.comp_apply]
      have hfd : (QuotientAddGroup.lift (BSub (baseChange K C) n).toAddSubgroup fwdZ hB_ker) (Submodule.Quotient.mk z) =
          ∑ i ∈ (eC z.1).support, Finsupp.single i (Submodule.Quotient.mk (p := BSub C n) ⟨eC z.1 i, hz i⟩) := by
        change fwdZ z = _
        ext j
        rw [Finsupp.finsetSum_apply]
        by_cases hj : j ∈ (eC z.1).support
        · rw [Finset.sum_eq_single j]
          · simp [fwdZ]
          · intro i _ hij; simp [Finsupp.single_eq_of_ne hij.symm]
          · intro h; exact absurd hj h
        · have hf0 : fwdZ z j = 0 := by
            have h0 : (⟨eC z.1 j, hz j⟩ : ZSub C n) = 0 := Subtype.ext (Finsupp.notMem_support_iff.mp hj)
            dsimp only [fwdZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [Finsupp.onFinset_apply, h0]; exact Submodule.Quotient.mk_zero (BSub C n)
          rw [hf0]
          symm
          exact Finset.sum_eq_zero fun i hi =>
            Finsupp.single_eq_of_ne (show j ≠ i from fun h => hj (h ▸ hi))
      change eH.symm ((QuotientAddGroup.lift (BSub (baseChange K C) n).toAddSubgroup fwdZ hB_ker) (Submodule.Quotient.mk z)) = _
      rw [hfd, map_sum]
      exact Finset.sum_congr rfl fun i _ => basisTenEquiv_symm_single i _
    rw [hq_sum, map_sum]
    have hsub : ∀ (s : Finset I),
        (∑ i ∈ s, invBase (b i ⊗ₜ[k] Submodule.Quotient.mk (p := BSub C n) ⟨eC z.1 i, hz i⟩)) =
        Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨∑ i ∈ s, b i ⊗ₜ[k] eC z.1 i,
          Submodule.sum_mem _ fun i _ => (LinearMap.baseChange_tmul (A := K) (C.d n) (b i) (eC z.1 i)).trans (by rw [show C.d n (eC z.1 i) = 0 from hz i, TensorProduct.tmul_zero]; rfl)⟩ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty]; rfl
      | cons i s hi ih =>
        rw [Finset.sum_cons, ih]
        change Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨b i ⊗ₜ[k] eC z.1 i, _⟩ +
          Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨∑ j ∈ s, b j ⊗ₜ[k] eC z.1 j, _⟩ =
          Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨∑ j ∈ s.cons i hi, b j ⊗ₜ[k] eC z.1 j, _⟩
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
        change b i ⊗ₜ[k] eC z.1 i + ∑ j ∈ s, b j ⊗ₜ[k] eC z.1 j = ∑ j ∈ s.cons i hi, b j ⊗ₜ[k] eC z.1 j
        exact (Finset.sum_cons (f := fun j => b j ⊗ₜ[k] eC z.1 j) hi).symm
    rw [hsub]
    congr 1; apply Subtype.ext
    change eC.symm (eC z.1) = z.1
    exact eC.symm_apply_apply z.1
  let eLinK : HGrp (baseChange K C) n ≃ₗ[K] (K ⊗[k] HGrp C n) :=
    { toFun := fwd
      invFun := invBase
      left_inv := hleft
      right_inv := hright
      map_add' := fwd.map_add'
      map_smul' := fun β x => by
        dsimp only [RingHom.id_apply]
        have hinv_smul : ∀ (β : K) (y : K ⊗[k] HGrp C n), invBase (β • y) = β • invBase y := by
          intro β y
          induction y using TensorProduct.induction_on with
          | zero => simp [map_zero]
          | add a b ha hb => simp [smul_add, map_add, ha, hb]
          | tmul α q =>
            refine Submodule.Quotient.induction_on _ q fun z => ?_
            change Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨(β * α) ⊗ₜ[k] z.1, _⟩ =
              β • Submodule.Quotient.mk (p := BSub (baseChange K C) n) ⟨α ⊗ₜ[k] z.1, _⟩
            rw [← Submodule.Quotient.mk_smul]; congr 1
        have := congrArg fwd (hinv_smul β (fwd x))
        rw [hright, hleft] at this
        exact this.symm }
  exact ⟨eLinK, hfwd_tmul⟩

private theorem bijective_baseChange_iff {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (g : V →ₗ[k] W) : Function.Bijective (LinearMap.baseChange K g) ↔ Function.Bijective g := by
  have hcomm : ⇑(basisTenEquiv (k := k) (K := K) W) ∘ ⇑(LinearMap.baseChange K g) =
      (fun f : Module.Basis.ofVectorSpaceIndex k K →₀ V => f.mapRange g g.map_zero) ∘
      ⇑(basisTenEquiv (k := k) (K := K) V) := by
    funext x; exact basisTenEquiv_baseChange g x
  have hW := (basisTenEquiv (k := k) (K := K) W).bijective
  have hV := (basisTenEquiv (k := k) (K := K) V).bijective
  have hstep : Function.Bijective ⇑(LinearMap.baseChange K g) ↔
      Function.Bijective (fun f : Module.Basis.ofVectorSpaceIndex k K →₀ V => f.mapRange g g.map_zero) := by
    calc Function.Bijective ⇑(LinearMap.baseChange K g)
        ↔ Function.Bijective (⇑(basisTenEquiv (k := k) (K := K) W) ∘ ⇑(LinearMap.baseChange K g)) := (hW.of_comp_iff' _).symm
      _ ↔ Function.Bijective ((fun f : Module.Basis.ofVectorSpaceIndex k K →₀ V => f.mapRange g g.map_zero) ∘ ⇑(basisTenEquiv (k := k) (K := K) V)) := by rw [hcomm]
      _ ↔ Function.Bijective (fun f : Module.Basis.ofVectorSpaceIndex k K →₀ V => f.mapRange g g.map_zero) := hV.of_comp_iff _
  rw [hstep]
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex k K) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : (Module.Basis.ofVectorSpace k K).repr 1 = 0 := Subsingleton.elim _ _
    exact one_ne_zero ((Module.Basis.ofVectorSpace k K).repr.injective (h0.trans (map_zero _).symm))
  constructor
  · intro ⟨hinj, hsurj⟩
    obtain ⟨i0⟩ := hne
    constructor
    · intro v₁ v₂ h
      have heq : (Finsupp.single i0 v₁).mapRange g g.map_zero = (Finsupp.single i0 v₂).mapRange g g.map_zero := by
        simp [Finsupp.mapRange_single, h]
      simpa using congrArg (fun f => f i0) (hinj heq)
    · intro w
      rcases hsurj (Finsupp.single i0 w) with ⟨f, hf⟩
      exact ⟨f i0, by simpa using congrArg (fun u => u i0) hf⟩
  · intro ⟨hinj, hsurj⟩
    constructor
    · intro f₁ f₂ h; ext i; exact hinj (congrArg (fun u => u i) h)
    · intro u
      let sec : W → V := fun w => (hsurj w).choose
      have hsec : ∀ w, g (sec w) = w := fun w => (hsurj w).choose_spec
      refine ⟨u.sum fun i w => Finsupp.single i (sec w), ?_⟩
      ext i
      rw [Finsupp.mapRange_apply, Finsupp.sum, Finsupp.finsetSum_apply, map_sum]
      by_cases hi : i ∈ u.support
      · rw [Finset.sum_eq_single i]
        · simp [hsec]
        · intro j _ hji; simp [Finsupp.single_eq_of_ne hji.symm]
        · intro h; exact absurd hi h
      · have hu0 : u i = 0 := Finsupp.notMem_support_iff.mp hi
        rw [Finset.sum_eq_zero (fun j hj => by
          rw [Finsupp.single_eq_of_ne (show i ≠ j from fun h => hi (h ▸ hj)), g.map_zero]), hu0]

theorem OMA.solution : type_of% @OMA.S_mo_306743.main := by
  intro k K _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro C n
    exact ⟨(cohomBC (k := k) (K := K) C n).1, (cohomBC (k := k) (K := K) C n).2⟩
  · intro C D φ
    have hnat : ∀ n : ℤ,
        (cohomBC (k := k) (K := K) D n).1.toLinearMap.comp (mapH (mapBC K φ) n) =
        (LinearMap.baseChange K (mapH φ n)).comp (cohomBC (k := k) (K := K) C n).1.toLinearMap := by
      intro n
      have hcomm_inv : ∀ y : K ⊗[k] HGrp C n,
          mapH (mapBC K φ) n ((cohomBC (k := k) (K := K) C n).1.symm y) =
          (cohomBC (k := k) (K := K) D n).1.symm (LinearMap.baseChange K (mapH φ n) y) := by
        intro y
        induction y using TensorProduct.induction_on with
        | zero => simp [map_zero]
        | add a b ha hb => simp [map_add, ha, hb]
        | tmul α q =>
          refine Submodule.Quotient.induction_on _ q fun z => ?_
          have hz0 : C.d n z.1 = 0 := z.2
          have h1 : (cohomBC (k := k) (K := K) C n).1.symm (α ⊗ₜ[k] Submodule.Quotient.mk z) =
              Submodule.Quotient.mk ⟨α ⊗ₜ[k] z.1, by exact (LinearMap.baseChange_tmul (A := K) (C.d n) α z.1).trans (by rw [hz0, TensorProduct.tmul_zero]; rfl)⟩ := by
            apply (cohomBC (k := k) (K := K) C n).1.injective
            rw [LinearEquiv.apply_symm_apply]
            exact ((cohomBC (k := k) (K := K) C n).2 α z).symm
          have h2 : (cohomBC (k := k) (K := K) D n).1.symm (α ⊗ₜ[k] Submodule.Quotient.mk ⟨φ.f n z.1, by
                change D.d n (φ.f n z.1) = 0; rw [← φ.comm n z.1, hz0, map_zero]⟩) =
              Submodule.Quotient.mk ⟨α ⊗ₜ[k] φ.f n z.1, by
                exact (LinearMap.baseChange_tmul (A := K) (D.d n) α (φ.f n z.1)).trans (by rw [← φ.comm n z.1, hz0, map_zero, TensorProduct.tmul_zero]; rfl)⟩ := by
            apply (cohomBC (k := k) (K := K) D n).1.injective
            rw [LinearEquiv.apply_symm_apply]
            exact ((cohomBC (k := k) (K := K) D n).2 α ⟨φ.f n z.1, by change D.d n (φ.f n z.1) = 0; rw [← φ.comm n z.1, hz0, map_zero]⟩).symm
          rw [h1]
          conv_rhs => rw [LinearMap.baseChange_tmul]
          change Submodule.Quotient.mk (p := BSub (baseChange K D) n) ⟨α ⊗ₜ[k] φ.f n z.1, _⟩ =
            (cohomBC (k := k) (K := K) D n).1.symm (α ⊗ₜ[k] Submodule.Quotient.mk _)
          exact h2.symm
      refine LinearMap.ext fun x => ?_
      have hx := hcomm_inv ((cohomBC (k := k) (K := K) C n).1 x)
      rw [LinearEquiv.symm_apply_apply] at hx
      have := congrArg (cohomBC (k := k) (K := K) D n).1 hx
      rw [LinearEquiv.apply_symm_apply] at this
      exact this
    have hbij_bc : ∀ n : ℤ,
        Function.Bijective (mapH (mapBC K φ) n) ↔ Function.Bijective (LinearMap.baseChange K (mapH φ n)) := by
      intro n
      have hcomm : ⇑(cohomBC (k := k) (K := K) D n).1 ∘ ⇑(mapH (mapBC K φ) n) =
          ⇑(LinearMap.baseChange K (mapH φ n)) ∘ ⇑(cohomBC (k := k) (K := K) C n).1 := by
        funext x; exact congrArg (fun θ => θ x) (hnat n)
      have hD := (cohomBC (k := k) (K := K) D n).1.bijective
      have hC := (cohomBC (k := k) (K := K) C n).1.bijective
      calc Function.Bijective ⇑(mapH (mapBC K φ) n)
          ↔ Function.Bijective (⇑(cohomBC (k := k) (K := K) D n).1 ∘ ⇑(mapH (mapBC K φ) n)) := (hD.of_comp_iff' _).symm
        _ ↔ Function.Bijective (⇑(LinearMap.baseChange K (mapH φ n)) ∘ ⇑(cohomBC (k := k) (K := K) C n).1) := by rw [hcomm]
        _ ↔ Function.Bijective ⇑(LinearMap.baseChange K (mapH φ n)) := hC.of_comp_iff _
    exact forall_congr' fun n => (bijective_baseChange_iff (K := K) (mapH φ n)).symm.trans (hbij_bc n).symm
  · intro C
    have hsplit : ∀ n : ℤ, ∃ s : HGrp C n →ₗ[k] ZSub C n, (BSub C n).mkQ.comp s = LinearMap.id := by
      intro n
      obtain ⟨H, hcompl⟩ := Submodule.exists_isCompl (BSub C n)
      have hbij : Function.Bijective ((BSub C n).mkQ.comp H.subtype) := by
        constructor
        · intro x y hxy
          have hsub : x.1 - y.1 ∈ BSub C n := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
            exact sub_eq_zero.mpr hxy
          have hmem : x.1 - y.1 ∈ BSub C n ⊓ H := ⟨hsub, H.sub_mem x.2 y.2⟩
          rw [hcompl.inf_eq_bot] at hmem
          exact Subtype.ext (sub_eq_zero.mp hmem)
        · intro q
          refine Submodule.Quotient.induction_on _ q fun z => ?_
          have hmem : z ∈ BSub C n ⊔ H := by rw [hcompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hmem with ⟨b, hb, h, hh, hbh⟩
          refine ⟨⟨h, hh⟩, ?_⟩
          change Submodule.Quotient.mk h = Submodule.Quotient.mk z
          rw [← hbh, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero (BSub C n)).mpr hb, zero_add]
      let e : H ≃ₗ[k] HGrp C n := LinearEquiv.ofBijective ((BSub C n).mkQ.comp H.subtype) hbij
      refine ⟨H.subtype.comp e.symm.toLinearMap, ?_⟩
      refine LinearMap.ext fun q => ?_
      exact e.apply_symm_apply q
    let sec : ∀ n : ℤ, HGrp C n →ₗ[k] ZSub C n := fun n => (hsplit n).choose
    have hsec : ∀ n : ℤ, (BSub C n).mkQ.comp (sec n) = LinearMap.id := fun n => (hsplit n).choose_spec
    let ψ : CochainCatMap (homolCx C) C :=
      { f := fun n => (ZSub C n).subtype.comp (sec n)
        comm := fun n x => by
          change (ZSub C (n + 1)).subtype (sec (n + 1) 0) = C.d n (sec n x).1
          rw [map_zero, map_zero, LinearMap.mem_ker.mp (sec n x).2] }
    refine ⟨ψ, fun n => ?_⟩
    have hprev0 : prevD (homolCx C) n = 0 := by
      change (ModuleCat.homEquiv (eqToHom _)).comp 0 = 0
      ext x; simp
    have hZtop : ∀ q : HGrp C n, q ∈ ZSub (homolCx C) n := fun _ => rfl
    have hmap : ∀ q : HGrp C n, mapH ψ n (Submodule.Quotient.mk ⟨q, hZtop q⟩) = q := by
      intro q
      change (BSub C n).mkQ (sec n q) = q
      exact congrArg (fun θ => θ q) (hsec n)
    have hmap' : ∀ z : ZSub (homolCx C) n, mapH ψ n (Submodule.Quotient.mk z) = z.1 := fun z => hmap z.1
    constructor
    · intro x y hxy
      rcases Submodule.Quotient.mk_surjective _ x with ⟨qx, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ y with ⟨qy, rfl⟩
      rw [hmap' qx, hmap' qy] at hxy
      exact congrArg Submodule.Quotient.mk (Subtype.ext hxy)
    · intro q
      exact ⟨Submodule.Quotient.mk ⟨q, hZtop q⟩, hmap q⟩
