import OMAStatements.S_mo_484375
import Mathlib

open Polynomial CommRing OMA.S_mo_484375 TensorProduct

private lemma isCompl_map_equiv {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {P Q : Submodule A M} (h : IsCompl P Q) (e : M ≃ₗ[A] M) :
    IsCompl (P.map e.toLinearMap) (Q.map e.toLinearMap) := by
  constructor
  · rw [disjoint_iff_inf_le]
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    have hxy : y = x := e.injective hyx
    have hx0 : x = 0 := Submodule.disjoint_def.mp h.disjoint x hx (hxy ▸ hy)
    simp [hx0]
  · rw [codisjoint_iff_le_sup]
    intro z _
    have hz : e.symm z ∈ P ⊔ Q := h.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hz
    have heq : z = e x + e y := by
      have := congrArg e hxy
      simpa [map_add] using this.symm
    rw [heq]
    exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private noncomputable def pushSub {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (M : Submodule A (ℕ →₀ A)) : Submodule B (ℕ →₀ B) :=
  Submodule.span B ((fun v : ℕ →₀ A => v.mapRange φ (map_zero _)) '' (M : Set (ℕ →₀ A)))

private lemma pushSub_id {A : Type} [CommRing A] (M : Submodule A (ℕ →₀ A)) :
    pushSub (RingHom.id A) M = M := by
  unfold pushSub
  have heq : (fun v : ℕ →₀ A => v.mapRange (RingHom.id A) (map_zero _)) '' (M : Set (ℕ →₀ A)) =
      (M : Set (ℕ →₀ A)) := by
    ext v; simp [Finsupp.mapRange_id]
  rw [heq, Submodule.span_eq]

private lemma pushSub_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (M : Submodule A (ℕ →₀ A)) :
    pushSub ψ (pushSub φ M) = pushSub (ψ.comp φ) M := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨v, hv, rfl⟩
      refine Submodule.subset_span ⟨v, hv, ?_⟩
      ext k; simp
    · simp [(pushSub (ψ.comp φ) M).zero_mem]
    · intro x y _ _ hx hy
      dsimp only
      rw [Finsupp.mapRange_add (map_add ψ)]
      exact (pushSub (ψ.comp φ) M).add_mem hx hy
    · intro b x _ hx
      dsimp only
      have : (b • x).mapRange ψ (map_zero _) = ψ b • x.mapRange ψ (map_zero _) := by
        ext k; simp [map_mul]
      rw [this]
      exact (pushSub (ψ.comp φ) M).smul_mem (ψ b) hx
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    have hmem : v.mapRange φ (map_zero _) ∈ pushSub φ M :=
      Submodule.subset_span ⟨v, hv, rfl⟩
    refine Submodule.subset_span ⟨v.mapRange φ (map_zero _), hmem, ?_⟩
    ext k; simp

private lemma pushSub_map_equiv {A : Type} [CommRing A] (e : (ℕ →₀ A) ≃ₗ[A] (ℕ →₀ A))
    (M : Submodule A (ℕ →₀ A)) :
    pushSub (RingHom.id A) (M.map e.toLinearMap) = M.map e.toLinearMap :=
  pushSub_id _

private noncomputable def baseChangeFinsupp {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] : B ⊗[A] (ℕ →₀ A) ≃ₗ[B] (ℕ →₀ B) :=
  let toF : B ⊗[A] (ℕ →₀ A) →ₗ[B] (ℕ →₀ B) :=
    AlgebraTensorModule.lift {
      toFun := fun b => {
        toFun := fun v => b • v.mapRange (algebraMap A B) (map_zero _)
        map_add' := fun u v => by
          ext k; simp [map_add, mul_add]
        map_smul' := fun a v => by
          ext k; simp [Algebra.smul_def, map_mul, mul_left_comm] }
      map_add' := fun b1 b2 => by ext v k; simp [add_mul]
      map_smul' := fun b1 b2 => by ext v k; simp [mul_assoc] }
  let invF : (ℕ →₀ B) →ₗ[B] B ⊗[A] (ℕ →₀ A) :=
    Finsupp.lsum B fun k =>
      { toFun := fun b => b ⊗ₜ[A] Finsupp.single k 1
        map_add' := fun b1 b2 => TensorProduct.add_tmul b1 b2 _
        map_smul' := fun b1 b2 => TensorProduct.smul_tmul' b1 b2 _ }
  LinearEquiv.ofLinearMap toF invF
    (by
      apply Finsupp.lhom_ext'
      intro k
      apply LinearMap.ext_ring
      change toF (invF (Finsupp.single k 1)) = Finsupp.single k 1
      dsimp only [toF, invF]
      rw [Finsupp.lsum_single]
      change AlgebraTensorModule.lift _ ((1 : B) ⊗ₜ[A] Finsupp.single k (1 : A)) = _
      rw [AlgebraTensorModule.lift_tmul]
      simp)
    (by
      apply LinearMap.ext
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u w ihu ihw => simp [map_add, ihu, ihw]
      | tmul b v =>
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add u w ihu ihw => simp [tmul_add, map_add, ihu, ihw]
        | single k a =>
          change invF (toF (b ⊗ₜ[A] Finsupp.single k a)) = b ⊗ₜ[A] Finsupp.single k a
          dsimp only [toF, invF]
          rw [AlgebraTensorModule.lift_tmul]
          change (Finsupp.lsum B _) (b • (Finsupp.single k a).mapRange (algebraMap A B) (map_zero _)) = _
          rw [Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, Finsupp.lsum_single]
          change (b * algebraMap A B a) ⊗ₜ[A] Finsupp.single k (1 : A) = b ⊗ₜ[A] Finsupp.single k a
          rw [show b * algebraMap A B a = a • b by rw [mul_comm, Algebra.smul_def],
            TensorProduct.smul_tmul, Finsupp.smul_single, smul_eq_mul, mul_one])

private lemma pushSub_props {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (M : Submodule A (ℕ →₀ A)) (Q : Submodule A (ℕ →₀ A)) (hMQ : IsCompl M Q) :
    IsCompl (pushSub φ M) (pushSub φ Q) ∧
      (letI : Algebra A B := φ.toAlgebra; Nonempty (B ⊗[A] M ≃ₗ[B] pushSub φ M)) := by
  letI : Algebra A B := φ.toAlgebra
  let ePQ : (M × Q) ≃ₗ[A] (ℕ →₀ A) := Submodule.prodEquivOfIsCompl M Q hMQ
  let eF : B ⊗[A] (ℕ →₀ A) ≃ₗ[B] (ℕ →₀ B) := baseChangeFinsupp
  let pTo : ((B ⊗[A] M) × (B ⊗[A] Q)) →ₗ[B] B ⊗[A] (M × Q) :=
    (AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) (LinearMap.inl A M Q)).comp (LinearMap.fst B _ _) +
    (AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) (LinearMap.inr A M Q)).comp (LinearMap.snd B _ _)
  let pInv : B ⊗[A] (M × Q) →ₗ[B] ((B ⊗[A] M) × (B ⊗[A] Q)) :=
    (AlgebraTensorModule.lift {
      toFun := fun b => {
        toFun := fun pq => (b ⊗ₜ[A] pq.1, b ⊗ₜ[A] pq.2)
        map_add' := fun x y => by ext <;> simp [tmul_add]
        map_smul' := fun a x => by
          ext <;> simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm] }
      map_add' := fun b1 b2 => by ext x <;> simp [add_tmul]
      map_smul' := fun b1 b2 => by ext x <;> simp [smul_tmul'] })
  let eProd : ((B ⊗[A] M) × (B ⊗[A] Q)) ≃ₗ[B] B ⊗[A] (M × Q) :=
    LinearEquiv.ofLinearMap pTo pInv
      (by
        apply LinearMap.ext
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add u w ihu ihw => simp [map_add, ihu, ihw]
        | tmul b pq =>
          rcases pq with ⟨x, y⟩
          simp [pTo, pInv, ← tmul_add])
      (by
        apply LinearMap.ext; rintro ⟨t1, t2⟩
        have hleft : ∀ u : B ⊗[A] M, pInv (pTo (u, 0)) = (u, 0) := fun u =>
          TensorProduct.induction_on u (by simp [pTo, pInv, Prod.zero_eq_mk])
            (fun b x => by simp [pTo, pInv])
            (fun u v hu hv => by
              rw [show (u + v, (0 : B ⊗[A] Q)) = (u, 0) + (v, 0) by ext <;> simp,
                map_add, map_add, hu, hv])
        have hright : ∀ v : B ⊗[A] Q, pInv (pTo (0, v)) = (0, v) := fun v =>
          TensorProduct.induction_on v (by simp [pTo, pInv, Prod.zero_eq_mk])
            (fun b y => by simp [pTo, pInv])
            (fun u v hu hv => by
              rw [show ((0 : B ⊗[A] M), u + v) = (0, u) + (0, v) by ext <;> simp,
                map_add, map_add, hu, hv])
        change pInv (pTo (t1, t2)) = (t1, t2)
        rw [show (t1, t2) = (t1, 0) + (0, t2) by ext <;> simp,
          map_add, map_add, hleft, hright])
  let eBC : ((B ⊗[A] M) × (B ⊗[A] Q)) ≃ₗ[B] (ℕ →₀ B) :=
    eProd ≪≫ₗ AlgebraTensorModule.congr (LinearEquiv.refl B B) ePQ ≪≫ₗ eF
  let ιM : B ⊗[A] M →ₗ[B] (ℕ →₀ B) := eBC.toLinearMap.comp (LinearMap.inl B _ _)
  let ιQ : B ⊗[A] Q →ₗ[B] (ℕ →₀ B) := eBC.toLinearMap.comp (LinearMap.inr B _ _)
  have hrange_eq : ∀ (N : Submodule A (ℕ →₀ A)) (ι : B ⊗[A] N →ₗ[B] (ℕ →₀ B)),
      (∀ (b : B) (x : N), ι (b ⊗ₜ[A] x) = b • x.1.mapRange φ (map_zero _)) →
      LinearMap.range ι = pushSub φ N := by
    intro N ι hι
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩
      refine TensorProduct.induction_on t ?_ ?_ ?_
      · simp [(pushSub φ N).zero_mem]
      · intro b x
        rw [hι]
        exact (pushSub φ N).smul_mem b (Submodule.subset_span ⟨x.1, x.2, rfl⟩)
      · intro x y hx hy
        rw [map_add]; exact (pushSub φ N).add_mem hx hy
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨1 ⊗ₜ[A] ⟨v, hv⟩, by rw [hι, one_smul]⟩
  have hrM : LinearMap.range ιM = pushSub φ M :=
    hrange_eq M ιM fun b x => by
      simp [ιM, eBC, eProd, pTo, eF, ePQ, baseChangeFinsupp]
      rfl
  have hrQ : LinearMap.range ιQ = pushSub φ Q :=
    hrange_eq Q ιQ fun b x => by
      simp [ιQ, eBC, eProd, pTo, eF, ePQ, baseChangeFinsupp]
      rfl
  have hcompl : IsCompl (pushSub φ M) (pushSub φ Q) := by
    rw [← hrM, ← hrQ]
    constructor
    · rw [disjoint_iff_inf_le]
      rintro z ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      have heq : eBC (x, 0) = eBC (0, y) := hy.symm
      have hpair := eBC.injective heq
      have hx0 : x = 0 := congrArg Prod.fst hpair
      simp [ιM, hx0]
    · rw [codisjoint_iff_le_sup]
      intro z _
      obtain ⟨⟨x, y⟩, hxy⟩ := eBC.surjective z
      rw [← hxy, show (x, y) = (x, 0) + (0, y) by ext <;> simp, map_add]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨y, rfl⟩
  have hinj : Function.Injective ιM :=
    eBC.injective.comp (LinearMap.inl_injective)
  have heqM : B ⊗[A] M ≃ₗ[B] pushSub φ M :=
    (LinearEquiv.ofInjective ιM hinj).trans (LinearEquiv.ofEq _ _ hrM)
  exact ⟨hcompl, ⟨heqM⟩⟩

private noncomputable def pushPInf {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (N : PInf A) : PInf B := by
  letI : Algebra A B := φ.toAlgebra
  let Q : Submodule A (ℕ →₀ A) := N.2.1.choose
  have hQ : IsCompl N.1 Q := N.2.1.choose_spec
  haveI : Module.Invertible A N.1 := N.2.2
  have hp := pushSub_props φ N.1 Q hQ
  have hinv : Module.Invertible B (pushSub φ N.1) :=
    Module.Invertible.congr hp.2.some
  exact ⟨pushSub φ N.1, ⟨pushSub φ Q, hp.1⟩, hinv⟩

private lemma cls_pushPInf {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (N : PInf A) :
    cls (pushPInf φ N) = Pic.mapRingHom φ (cls N) := by
  letI : Algebra A B := φ.toAlgebra
  haveI : Module.Invertible A N.1 := N.2.2
  have hp := (pushSub_props φ N.1 N.2.1.choose N.2.1.choose_spec).2
  haveI : Module.Invertible B (pushSub φ N.1) := Module.Invertible.congr hp.some
  change Pic.mk B (pushSub φ N.1) = Pic.mapRingHom φ (Pic.mk A N.1)
  rw [Pic.mapRingHom, Pic.mapAlgebra_apply]
  exact Pic.mk_eq_mk_iff.mpr ⟨hp.some.symm.trans
    (AlgebraTensorModule.congr (LinearEquiv.refl B B) (Pic.mk.linearEquiv A N.1).symm)⟩

private lemma exists_PInf_of_pic {R : Type} [CommRing R] (c : Pic R) :
    ∃ N : PInf R, cls N = c := by
  haveI : Module.Invertible R c := inferInstance
  obtain ⟨n, f, hf_surj⟩ := Module.Finite.exists_fin' R c
  obtain ⟨g, hgf⟩ := Module.projective_lifting_property f LinearMap.id hf_surj
  let emb : (Fin n → R) →ₗ[R] (ℕ →₀ R) :=
    Finsupp.lsum R (fun i : Fin n => Finsupp.lsingle (i : ℕ)) ∘ₗ
      (Finsupp.linearEquivFunOnFinite R R (Fin n)).symm.toLinearMap
  let proj : (ℕ →₀ R) →ₗ[R] (Fin n → R) :=
    Finsupp.lsum R (fun k : ℕ =>
      if h : k < n then LinearMap.single R (fun _ : Fin n => R) ⟨k, h⟩ else 0)
  have hpe : proj.comp emb = LinearMap.id := by
    apply LinearMap.ext; intro v; funext i
    have hv : (Finsupp.linearEquivFunOnFinite R R (Fin n)).symm v =
        ∑ j : Fin n, Finsupp.single j (v j) := by
      ext j; simp [Finsupp.single_apply]
    change proj (Finsupp.lsum R (fun j : Fin n => Finsupp.lsingle (j : ℕ))
      ((Finsupp.linearEquivFunOnFinite R R (Fin n)).symm v)) i = v i
    rw [hv, map_sum, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [proj, i.2]
    · intro j _ hji; simp [proj, j.2, Pi.single_eq_of_ne hji.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  let ι : c →ₗ[R] (ℕ →₀ R) := emb.comp g
  let r : (ℕ →₀ R) →ₗ[R] c := f.comp proj
  have hri : r.comp ι = LinearMap.id := by
    apply LinearMap.ext; intro x
    have h1 : proj (emb (g x)) = g x := congrFun (congrArg DFunLike.coe hpe) (g x)
    have h2 : f (g x) = x := congrFun (congrArg DFunLike.coe hgf) x
    change f (proj (emb (g x))) = x
    rw [h1, h2]
  let Nsub : Submodule R (ℕ →₀ R) := LinearMap.range ι
  have hι_inj : Function.Injective ι := Function.LeftInverse.injective fun x => by
    have := congrFun (congrArg DFunLike.coe hri) x; simpa using this
  have hcompl : IsCompl Nsub (LinearMap.ker r) := by
    constructor
    · rw [disjoint_iff_inf_le]
      rintro z ⟨⟨x, rfl⟩, hz⟩
      have hx : x = 0 := by
        have := congrFun (congrArg DFunLike.coe hri) x
        change r (ι x) = x at this
        rw [LinearMap.mem_ker.mp hz] at this
        exact this.symm
      simp [hx]
    · rw [codisjoint_iff_le_sup]
      intro z _
      rw [show z = ι (r z) + (z - ι (r z)) by abel]
      refine Submodule.add_mem_sup ⟨r z, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub]
      have := congrFun (congrArg DFunLike.coe hri) (r z)
      change r (ι (r z)) = r z at this
      rw [this, sub_self]
  let eN : c ≃ₗ[R] Nsub := LinearEquiv.ofInjective ι hι_inj
  haveI : Module.Invertible R Nsub := Module.Invertible.congr eN
  let N : PInf R := ⟨Nsub, ⟨LinearMap.ker r, hcompl⟩, inferInstance⟩
  refine ⟨N, ?_⟩
  change Pic.mk R Nsub = c
  exact Pic.mk_eq_iff.mpr ⟨eN.symm⟩

private lemma shear_homotopic {R : Type} [CommRing R] (N : PInf R)
    (g : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R)) (hsq : g.comp g = 0) :
    let α : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
      LinearEquiv.ofLinearMap (LinearMap.id + g) (LinearMap.id - g)
        (LinearMap.ext fun v => by
          have hg2 : g (g v) = 0 := congrFun (congrArg DFunLike.coe hsq) v
          simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.id_apply, map_sub, hg2]; abel)
        (LinearMap.ext fun v => by
          have hg2 : g (g v) = 0 := congrFun (congrArg DFunLike.coe hsq) v
          simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.id_apply, map_add, hg2]; abel)
    Homotopic N ⟨N.1.map α.toLinearMap, by
      obtain ⟨Q, hQ⟩ := N.2.1
      haveI := N.2.2
      exact ⟨⟨Q.map α.toLinearMap, isCompl_map_equiv hQ α⟩,
        Module.Invertible.congr (α.submoduleMap N.1)⟩⟩ := by
  intro α
  let gX : (ℕ →₀ R[X]) →ₗ[R[X]] (ℕ →₀ R[X]) :=
    Finsupp.lsum R[X] fun k =>
      { toFun := fun p => p • (g (Finsupp.single k 1)).mapRange C (map_zero _)
        map_add' := fun p1 p2 => add_smul p1 p2 _
        map_smul' := fun p1 p2 => mul_smul p1 p2 _ }
  have hgX_eval : ∀ (a : R) (w : ℕ →₀ R[X]),
      (gX w).mapRange (evalRingHom a) (map_zero _) =
        g (w.mapRange (evalRingHom a) (map_zero _)) := by
    intro a w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add u v ihu ihv =>
      rw [map_add, Finsupp.mapRange_add (map_add _), ihu, ihv,
        Finsupp.mapRange_add (map_add _), map_add]
    | single k p =>
      simp only [gX, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.mapRange_single]
      have hg_ev : g (Finsupp.single k (evalRingHom a p)) =
          evalRingHom a p • g (Finsupp.single k 1) := by
        rw [show Finsupp.single k (evalRingHom a p) = evalRingHom a p • Finsupp.single k (1 : R) by simp,
          map_smul]
      rw [hg_ev]
      ext j
      simp
  have hgX_sq : gX.comp gX = 0 := by
    apply Finsupp.lhom_ext'
    intro k
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply, gX,
      Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
    have hmap : ∀ (v : ℕ →₀ R), gX (v.mapRange C (map_zero _)) =
        (g v).mapRange C (map_zero _) := by
      intro v
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add u w ihu ihw =>
        rw [Finsupp.mapRange_add (map_add _), map_add, ihu, ihw, map_add,
          Finsupp.mapRange_add (map_add _)]
      | single j r =>
        simp only [gX, Finsupp.mapRange_single, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
        ext i
        have hg_r : g (Finsupp.single j r) = r • g (Finsupp.single j 1) := by
          rw [show Finsupp.single j r = r • Finsupp.single j (1 : R) by simp, map_smul]
        rw [hg_r]
        simp [map_mul]
    rw [hmap]
    have h0 : g (g (Finsupp.single k 1)) = 0 := congrFun (congrArg DFunLike.coe hsq) _
    rw [h0]; simp
  let Xg : (ℕ →₀ R[X]) →ₗ[R[X]] (ℕ →₀ R[X]) := (X : R[X]) • gX
  have hXg_sq : Xg.comp Xg = 0 := by
    apply LinearMap.ext; intro v
    change (X : R[X]) • gX ((X : R[X]) • gX v) = 0
    have hg2 : gX (gX v) = 0 := congrFun (congrArg DFunLike.coe hgX_sq) v
    rw [map_smul, hg2, smul_zero, smul_zero]
  let αX : (ℕ →₀ R[X]) ≃ₗ[R[X]] (ℕ →₀ R[X]) :=
    LinearEquiv.ofLinearMap (LinearMap.id + Xg) (LinearMap.id - Xg)
      (LinearMap.ext fun v => by
        have h0 : Xg (Xg v) = 0 := congrFun (congrArg DFunLike.coe hXg_sq) v
        change (v - Xg v) + Xg (v - Xg v) = v
        rw [map_sub, h0, sub_zero]; abel)
      (LinearMap.ext fun v => by
        have h0 : Xg (Xg v) = 0 := congrFun (congrArg DFunLike.coe hXg_sq) v
        change (v + Xg v) - Xg (v + Xg v) = v
        rw [map_add, h0, add_zero]; abel)
  let NC : PInf R[X] := pushPInf C N
  let M : PInf R[X] := ⟨NC.1.map αX.toLinearMap, by
    obtain ⟨Q, hQ⟩ := NC.2.1
    haveI := NC.2.2
    exact ⟨⟨Q.map αX.toLinearMap, isCompl_map_equiv hQ αX⟩,
      Module.Invertible.congr (αX.submoduleMap NC.1)⟩⟩
  have hspec : ∀ (a : R), specialize a M.1 =
      (N.1.map (LinearMap.id + a • g)) := by
    intro a
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      have hev : (αX u).mapRange (evalRingHom a) (map_zero _) =
          ((LinearMap.id : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R)) + a • g) (u.mapRange (evalRingHom a) (map_zero _)) := by
        ext k
        change eval a (u k + X * gX u k) =
          eval a (u k) + a * g (u.mapRange (evalRingHom a) (map_zero _)) k
        rw [eval_add, eval_mul, eval_X,
          show eval a (gX u k) = ((gX u).mapRange (evalRingHom a) (map_zero _)) k from rfl,
          hgX_eval]
      change (αX u).mapRange (evalRingHom a) (map_zero _) ∈ N.1.map (LinearMap.id + a • g)
      rw [hev]
      have hum : u.mapRange (evalRingHom a) (map_zero _) ∈ N.1 := by
        have h1 : u.mapRange (evalRingHom a) (map_zero _) ∈ pushSub (evalRingHom a) NC.1 :=
          Submodule.subset_span ⟨u, hu, rfl⟩
        have h2 : pushSub (evalRingHom a) NC.1 = N.1 := by
          rw [show NC.1 = pushSub C N.1 from rfl, pushSub_comp]
          have hcomp : (evalRingHom a).comp C = RingHom.id R := by ext r; simp
          rw [hcomp, pushSub_id]
        exact h2 ▸ h1
      exact ⟨_, hum, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      have hu_mem : v.mapRange C (map_zero _) ∈ NC.1 :=
        Submodule.subset_span ⟨v, hv, rfl⟩
      have hw_mem : αX (v.mapRange C (map_zero _)) ∈ M.1 := ⟨_, hu_mem, rfl⟩
      refine Submodule.subset_span ⟨_, hw_mem, ?_⟩
      ext k
      change eval a (v.mapRange C (map_zero _) k + X * gX (v.mapRange C (map_zero _)) k) =
        v k + a * g v k
      have h1 : (v.mapRange C (map_zero _)).mapRange (evalRingHom a) (map_zero _) = v := by
        ext j; change eval a (C (v j)) = v j; exact eval_C
      rw [eval_add, eval_mul, eval_X,
        show eval a (v.mapRange C (map_zero _) k) = eval a (C (v k)) from rfl, eval_C,
        show eval a (gX (v.mapRange C (map_zero _)) k) =
          ((gX (v.mapRange C (map_zero _))).mapRange (evalRingHom a) (map_zero _)) k from rfl,
        hgX_eval, h1]
  refine ⟨M, ?_, ?_⟩
  · rw [hspec 0]; ext v; simp
  · rw [hspec 1]; ext v; simp [α]

theorem OMA.solution : type_of% @OMA.S_mo_484375.main := by
  have hhom_cls : ∀ {R : Type} [CommRing R], PicInvariant R →
      ∀ N0 N1 : PInf R, Homotopic N0 N1 → cls N0 = cls N1 := by
    intro R _ hinv N0 N1 ⟨M, h0, h1⟩
    obtain ⟨c, hc⟩ := hinv (cls M)
    have hspec_cls : ∀ (a : R) (N : PInf R), specialize a M.1 = N.1 →
        cls N = Pic.mapRingHom (evalRingHom a) (cls M) := by
      intro a N hN
      have hpush : pushPInf (evalRingHom a) M = N := Subtype.ext (show pushSub (evalRingHom a) M.1 = N.1 from hN)
      rw [← hpush, cls_pushPInf]
    rw [hspec_cls 0 N0 h0, hspec_cls 1 N1 h1, ← hc,
      ← Pic.mapRingHom_algebraMap, Pic.mapRingHom_mapRingHom, Pic.mapRingHom_mapRingHom]
    have he0 : (evalRingHom (0 : R)).comp (algebraMap R R[X]) = RingHom.id R := by
      ext r; simp
    have he1 : (evalRingHom (1 : R)).comp (algebraMap R R[X]) = RingHom.id R := by
      ext r; simp
    rw [he0, he1]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: PicInvariant R → Quot Homotopic ≃ Pic R
    intro R _ hinv
    let toF : Quot (Homotopic (R := R)) → Pic R := Quot.lift cls (hhom_cls hinv)
    have hsurj : Function.Surjective toF := fun c => by
      obtain ⟨N, hN⟩ := exists_PInf_of_pic c
      exact ⟨Quot.mk _ N, hN⟩
    have hinj : Function.Injective toF := by
      intro q0 q1 hq
      induction q0 using Quot.ind with | _ N0 =>
      induction q1 using Quot.ind with | _ N1 =>
      change cls N0 = cls N1 at hq
      haveI : Module.Invertible R N0.1 := N0.2.2
      haveI : Module.Invertible R N1.1 := N1.2.2
      have ⟨e⟩ : Nonempty (N0.1 ≃ₗ[R] N1.1) := Pic.mk_eq_mk_iff.mp hq
      obtain ⟨Q0, hQ0⟩ := N0.2.1
      obtain ⟨Q1, hQ1⟩ := N1.2.1
      obtain ⟨S0, hS0⟩ := Module.Finite.fg_top (R := R) (M := N0.1)
      obtain ⟨S1, hS1⟩ := Module.Finite.fg_top (R := R) (M := N1.1)
      classical
      let m : ℕ := ((S0.biUnion fun v => v.1.support) ∪ (S1.biUnion fun v => v.1.support)).sup id + 1
      have hsupp0 : ∀ v ∈ N0.1, ∀ k, m ≤ k → v k = 0 := by
        intro v hv k hk
        have hv_mem : (⟨v, hv⟩ : N0.1) ∈ Submodule.span R (S0 : Set N0.1) := by
          rw [hS0]; trivial
        change (⟨v, hv⟩ : N0.1).1 k = 0
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_mem
        · intro x hx
          by_contra hnz
          have hmem : k ∈ (S0.biUnion fun w => w.1.support) ∪ (S1.biUnion fun w => w.1.support) :=
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hx, Finsupp.mem_support_iff.mpr hnz⟩)
          have hle : k ≤ ((S0.biUnion fun w => w.1.support) ∪ (S1.biUnion fun w => w.1.support)).sup id :=
            Finset.le_sup (f := id) hmem
          dsimp [m] at hk; omega
        · simp
        · intro x y _ _ hx hy; change x.1 k + y.1 k = 0; rw [hx, hy, add_zero]
        · intro r x _ hx; change r * x.1 k = 0; rw [hx, mul_zero]
      have hsupp1 : ∀ v ∈ N1.1, ∀ k, m ≤ k → v k = 0 := by
        intro v hv k hk
        have hv_mem : (⟨v, hv⟩ : N1.1) ∈ Submodule.span R (S1 : Set N1.1) := by
          rw [hS1]; trivial
        change (⟨v, hv⟩ : N1.1).1 k = 0
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_mem
        · intro x hx
          by_contra hnz
          have hmem : k ∈ (S0.biUnion fun w => w.1.support) ∪ (S1.biUnion fun w => w.1.support) :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, Finsupp.mem_support_iff.mpr hnz⟩)
          have hle : k ≤ ((S0.biUnion fun w => w.1.support) ∪ (S1.biUnion fun w => w.1.support)).sup id :=
            Finset.le_sup (f := id) hmem
          dsimp [m] at hk; omega
        · simp
        · intro x y _ _ hx hy; change x.1 k + y.1 k = 0; rw [hx, hy, add_zero]
        · intro r x _ hx; change r * x.1 k = 0; rw [hx, mul_zero]
      let truncLow : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
        Finsupp.lsum R fun k => if k < m then Finsupp.lsingle k else 0
      let sh : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
        Finsupp.lsum R fun k => Finsupp.lsingle (k + m)
      let unsh : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
        Finsupp.lsum R fun k => if m ≤ k then Finsupp.lsingle (k - m) else 0
      have htr_apply : ∀ (x : ℕ →₀ R) (j : ℕ), truncLow x j = if j < m then x j else 0 := by
        intro x j
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add a b iha ihb =>
          rw [map_add, Finsupp.add_apply, iha, ihb, Finsupp.add_apply]
          split_ifs <;> simp
        | single k r =>
          simp only [truncLow, Finsupp.lsum_single]
          by_cases hk : k < m <;> by_cases hj : j < m <;>
            simp [hk, hj, Finsupp.single_apply] <;> intro h <;> omega
      have hunsh_apply : ∀ (x : ℕ →₀ R) (j : ℕ), unsh x j = x (j + m) := by
        intro x j
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add a b iha ihb => rw [map_add, Finsupp.add_apply, iha, ihb, Finsupp.add_apply]
        | single k r =>
          simp only [unsh, Finsupp.lsum_single]
          by_cases hk : m ≤ k
          · simp [hk, Finsupp.single_apply]; split_ifs with h1 h2 <;> first | rfl | omega
          · simp [hk, Finsupp.single_apply]; intro h; omega
      have htr_low : ∀ v : ℕ →₀ R, (∀ k, m ≤ k → v k = 0) → truncLow v = v := by
        intro v hv; ext j; rw [htr_apply]
        by_cases hj : j < m
        · simp [hj]
        · simp [hj, hv j (by omega)]
      have htr_high : ∀ v : ℕ →₀ R, truncLow (sh v) = 0 := fun v => by
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add u w ihu ihw => rw [map_add, map_add, ihu, ihw, add_zero]
        | single k r =>
          ext j; rw [htr_apply]
          simp only [sh, Finsupp.lsum_single, Finsupp.lsingle_apply, Finsupp.zero_apply,
            Finsupp.single_apply]
          split_ifs with h1 h2 <;> first | rfl | omega
      have hunsh_sh : unsh.comp sh = LinearMap.id := by
        apply Finsupp.lhom_ext'; intro k; apply LinearMap.ext_ring
        ext j
        change unsh (sh (Finsupp.single k 1)) j = Finsupp.single k 1 j
        rw [hunsh_apply]
        simp [sh, Finsupp.single_apply]
      have hunsh_low : ∀ v : ℕ →₀ R, (∀ k, m ≤ k → v k = 0) → unsh v = 0 := fun v hv => by
        ext j; rw [hunsh_apply, hv (j + m) (by omega), Finsupp.zero_apply]
      let p0 : (ℕ →₀ R) →ₗ[R] N0.1 :=
        (Submodule.projectionOnto N0.1 Q0 hQ0).comp truncLow
      let p1 : (ℕ →₀ R) →ₗ[R] N1.1 :=
        (Submodule.projectionOnto N1.1 Q1 hQ1).comp truncLow
      have hp0_id : ∀ x : N0.1, p0 x.1 = x := fun x => by
        change Submodule.projectionOnto N0.1 Q0 hQ0 (truncLow x.1) = x
        rw [htr_low x.1 (hsupp0 x.1 x.2)]
        exact Submodule.projectionOnto_apply_left hQ0 x
      have hp1_id : ∀ y : N1.1, p1 y.1 = y := fun y => by
        change Submodule.projectionOnto N1.1 Q1 hQ1 (truncLow y.1) = y
        rw [htr_low y.1 (hsupp1 y.1 y.2)]
        exact Submodule.projectionOnto_apply_left hQ1 y
      have hp0_sh : ∀ v : ℕ →₀ R, p0 (sh v) = 0 := fun v => by
        change Submodule.projectionOnto N0.1 Q0 hQ0 (truncLow (sh v)) = 0
        rw [htr_high, map_zero]
      have hp1_sh : ∀ v : ℕ →₀ R, p1 (sh v) = 0 := fun v => by
        change Submodule.projectionOnto N1.1 Q1 hQ1 (truncLow (sh v)) = 0
        rw [htr_high, map_zero]
      let g1 : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := sh.comp (N1.1.subtype.comp (e.toLinearMap.comp p0))
      have hg1_sq : g1.comp g1 = 0 := LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, g1, hp0_sh, map_zero]
      let g2 : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := -(N0.1.subtype.comp (e.symm.toLinearMap.comp (p1.comp unsh)))
      have hg2_sq : g2.comp g2 = 0 := LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.zero_apply, g2, map_neg, neg_neg]
        change (e.symm (p1 (unsh (e.symm (p1 (unsh v))).1))).1 = 0
        rw [hunsh_low _ (hsupp0 _ (e.symm (p1 (unsh v))).2), map_zero, map_zero]; rfl
      let g3 : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := N1.1.subtype.comp (p1.comp unsh)
      have hg3_sq : g3.comp g3 = 0 := LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, g3]
        change (p1 (unsh (p1 (unsh v)).1)).1 = 0
        rw [hunsh_low _ (hsupp1 _ (p1 (unsh v)).2), map_zero]; rfl
      let g4 : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := -(sh.comp (N1.1.subtype.comp p1))
      have hg4_sq : g4.comp g4 = 0 := LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.zero_apply, g4, map_neg, neg_neg,
          hp1_sh, map_zero]
      have h1_rel := shear_homotopic N0 g1 hg1_sq
      set G_e : PInf R := ⟨N0.1.map (LinearMap.id + g1), _⟩
      have hG_e_eq : ∀ v : ℕ →₀ R, v ∈ G_e.1 ↔ ∃ x : N0.1, v = x.1 + sh (e x).1 := by
        intro v; constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨⟨u, hu⟩, by
            simp only [LinearMap.add_apply, LinearMap.id_apply, g1, LinearMap.comp_apply,
              hp0_id ⟨u, hu⟩, LinearEquiv.coe_coe, Submodule.coe_subtype]⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x.1, x.2, by
            simp only [LinearMap.add_apply, LinearMap.id_apply, g1, LinearMap.comp_apply,
              hp0_id x, LinearEquiv.coe_coe, Submodule.coe_subtype]⟩
      set S_1 : PInf R := ⟨G_e.1.map (LinearMap.id + g2), _⟩
      have h2_rel := shear_homotopic G_e g2 hg2_sq
      have hS_1_eq : S_1.1 = N1.1.map sh := by
        ext v; constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨x, rfl⟩ := (hG_e_eq w).mp hw
          refine ⟨(e x).1, (e x).2, ?_⟩
          have hu_eq : unsh (x.1 + sh (e x).1) = (e x).1 := by
            rw [map_add, hunsh_low x.1 (hsupp0 x.1 x.2), zero_add]
            exact congrFun (congrArg DFunLike.coe hunsh_sh) (e x).1
          simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.neg_apply, g2,
            LinearMap.comp_apply, hu_eq, hp1_id (e x), LinearEquiv.coe_coe,
            LinearEquiv.symm_apply_apply, Submodule.coe_subtype]
          abel
        · rintro ⟨y, hy, rfl⟩
          refine ⟨(e.symm ⟨y, hy⟩).1 + sh y,
            (hG_e_eq _).mpr ⟨e.symm ⟨y, hy⟩, by rw [e.apply_symm_apply]⟩, ?_⟩
          have hu_eq : unsh ((e.symm ⟨y, hy⟩).1 + sh y) = y := by
            rw [map_add, hunsh_low _ (hsupp0 _ (e.symm ⟨y, hy⟩).2), zero_add]
            exact congrFun (congrArg DFunLike.coe hunsh_sh) y
          simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.neg_apply, g2,
            LinearMap.comp_apply, hu_eq, hp1_id ⟨y, hy⟩, LinearEquiv.coe_coe,
            Submodule.coe_subtype]
          abel
      have h3_rel := shear_homotopic S_1 g3 hg3_sq
      set G_id : PInf R := ⟨S_1.1.map (LinearMap.id + g3), _⟩
      have hG_id_eq : ∀ v : ℕ →₀ R, v ∈ G_id.1 ↔ ∃ y : N1.1, v = y.1 + sh y.1 := by
        intro v; constructor
        · rintro ⟨w, hw, rfl⟩
          rw [hS_1_eq] at hw
          obtain ⟨y, hy, rfl⟩ := hw
          have hu_eq : unsh (sh y) = y := congrFun (congrArg DFunLike.coe hunsh_sh) y
          refine ⟨⟨y, hy⟩, ?_⟩
          simp only [LinearMap.add_apply, LinearMap.id_apply, g3, LinearMap.comp_apply,
            hu_eq, hp1_id ⟨y, hy⟩, Submodule.coe_subtype]
          exact add_comm _ _
        · rintro ⟨y, rfl⟩
          refine ⟨sh y.1, hS_1_eq.symm ▸ ⟨y.1, y.2, rfl⟩, ?_⟩
          have hu_eq : unsh (sh y.1) = y.1 := congrFun (congrArg DFunLike.coe hunsh_sh) y.1
          simp only [LinearMap.add_apply, LinearMap.id_apply, g3, LinearMap.comp_apply,
            hu_eq, hp1_id y, Submodule.coe_subtype]
          exact add_comm _ _
      have h4_rel := shear_homotopic G_id g4 hg4_sq
      have hEnd_eq : G_id.1.map (LinearMap.id + g4) = N1.1 := by
        ext v; constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨y, rfl⟩ := (hG_id_eq w).mp hw
          have hp_eq : p1 (y.1 + sh y.1) = y := by
            rw [map_add, hp1_id y, hp1_sh, add_zero]
          simpa [g4, hp_eq] using y.2
        · intro hv
          refine ⟨v + sh v, (hG_id_eq _).mpr ⟨⟨v, hv⟩, rfl⟩, ?_⟩
          have hp_eq : p1 (v + sh v) = ⟨v, hv⟩ := by
            rw [map_add, hp1_id ⟨v, hv⟩, hp1_sh, add_zero]
          simp [g4, hp_eq]
      have h1s : Quot.mk (Homotopic (R := R)) N0 = Quot.mk _ G_e := Quot.sound h1_rel
      have h2s : Quot.mk (Homotopic (R := R)) G_e = Quot.mk _ S_1 := Quot.sound h2_rel
      have h3s : Quot.mk (Homotopic (R := R)) S_1 = Quot.mk _ G_id := Quot.sound h3_rel
      have h4s : Quot.mk (Homotopic (R := R)) G_id = Quot.mk _ N1 := by
        have h4s' : Quot.mk (Homotopic (R := R)) G_id = Quot.mk _ _ := Quot.sound h4_rel
        exact h4s'.trans (congrArg (Quot.mk (Homotopic (R := R))) (Subtype.ext hEnd_eq))
      exact h1s.trans (h2s.trans (h3s.trans h4s))
    exact ⟨Equiv.ofBijective toF ⟨hinj, hsurj⟩, fun _ => rfl⟩
  · -- Part 2: homotopy invariance on PInf R[X] implies PicInvariant R
    intro R _ hinv p
    obtain ⟨N, hN⟩ := exists_PInf_of_pic p
    -- Scale variable X ↦ t * X via φ : R[X] →+* R[X][X]
    let φ : R[X] →+* R[X][X] := Polynomial.eval₂RingHom (C.comp C) (Polynomial.X * C Polynomial.X)
    let M : PInf R[X][X] := pushPInf φ N
    let N0 : PInf R[X] := pushPInf (evalRingHom 0) M
    let N1 : PInf R[X] := pushPInf (evalRingHom 1) M
    have hhom : Homotopic N0 N1 := ⟨M, rfl, rfl⟩
    have hcls_eq : cls N0 = cls N1 := hinv N0 N1 hhom
    have h1_comp : (evalRingHom (1 : R[X])).comp φ = RingHom.id R[X] := by
      apply Polynomial.ringHom_ext'
      · ext r; simp [φ]
      · simp [φ]
    have h0_comp : (evalRingHom (0 : R[X])).comp φ = C.comp (evalRingHom (0 : R)) := by
      apply Polynomial.ringHom_ext'
      · ext r; simp [φ]
      · simp [φ]
    have hN1_eq : cls N1 = p := by
      rw [show N1 = pushPInf (evalRingHom 1) M from rfl, cls_pushPInf,
        show M = pushPInf φ N from rfl, cls_pushPInf, Pic.mapRingHom_mapRingHom,
        h1_comp, Pic.mapRingHom_id_apply, hN]
    have hN0_eq : cls N0 = Pic.mapAlgebra R R[X] (cls (pushPInf (evalRingHom 0) N)) := by
      rw [show N0 = pushPInf (evalRingHom 0) M from rfl, cls_pushPInf,
        show M = pushPInf φ N from rfl, cls_pushPInf, Pic.mapRingHom_mapRingHom,
        h0_comp, ← Pic.mapRingHom_mapRingHom, ← cls_pushPInf, ← Pic.mapRingHom_algebraMap]
      rfl
    exact ⟨cls (pushPInf (evalRingHom 0) N), hN0_eq.symm.trans (hcls_eq.trans hN1_eq)⟩
  · -- Part 3: fields satisfy PicInvariant k
    intro k _
    have : Subsingleton (Pic k[X]) := Pic.subsingleton_iff.mpr fun M _ _ _ =>
      Module.free_of_finite_type_torsion_free'
    intro p
    exact ⟨1, Subsingleton.elim _ _⟩
