import OMAStatements.S_mo_290260

open scoped TensorProduct DirectSum
open OMA.S_mo_290260

private lemma coact_of_mem {R : Type} [CommRing R] {G : Type} [AddGroup G] [DecidableEq G]
    {B : Type} [CommRing B] [Algebra R B]
    (𝒜 : G → Submodule R B) [GradedRing 𝒜]
    {g : G} {x : B} (hx : x ∈ 𝒜 g) :
    coact 𝒜 x = x ⊗ₜ[R] Finsupp.single g (1 : R) := by
  simp only [coact, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx]
  change (DirectSum.toModule R G (B ⊗[R] (G →₀ R)) _)
      (DirectSum.lof R G (fun i => 𝒜 i) g ⟨x, hx⟩) = _
  simp [DirectSum.toModule_lof]

private lemma galoisMap_tmul_of_mem {R : Type} [CommRing R] {G : Type} [AddGroup G] [DecidableEq G]
    {B : Type} [CommRing B] [Algebra R B]
    (𝒜 : G → Submodule R B) [GradedRing 𝒜]
    (a : B) {g : G} {x : B} (hx : x ∈ 𝒜 g) :
    galoisMap 𝒜 (a ⊗ₜ[degZeroSubalgebra 𝒜] x) = (a * x) ⊗ₜ[R] Finsupp.single g (1 : R) := by
  change mulLeftTensor a (coact 𝒜 x) = _
  rw [coact_of_mem 𝒜 hx]
  simp [mulLeftTensor]

private noncomputable def evalCoord {R : Type} [CommRing R] {G : Type} {B : Type} [CommRing B]
    [Algebra R B] (g : G) : (B ⊗[R] (G →₀ R)) →ₗ[R] B :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun f => f g • a
          map_add' := fun f₁ f₂ => by simp [add_smul]
          map_smul' := fun r f => by simp [mul_smul] }
      map_add' := fun a₁ a₂ => by ext f; simp [smul_add]
      map_smul' := fun r a => LinearMap.ext fun f => (smul_comm r (f g) a).symm }

private lemma evalCoord_coact {R : Type} [CommRing R] {G : Type} [AddGroup G] [DecidableEq G]
    {B : Type} [CommRing B] [Algebra R B]
    (𝒜 : G → Submodule R B) [GradedRing 𝒜]
    (b : B) (g : G) :
    evalCoord g (coact 𝒜 b) = (DirectSum.decompose 𝒜 b g : B) := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous h x =>
    rw [coact_of_mem 𝒜 x.2]
    change (Finsupp.single h (1 : R) g) • (x : B) = _
    by_cases hgh : g = h
    · subst hgh
      simp [DirectSum.decompose_of_mem _ x.2]
    · rw [Finsupp.single_eq_of_ne hgh, zero_smul,
        DirectSum.decompose_of_mem _ x.2, DirectSum.of_eq_of_ne _ _ _ hgh,
        ZeroMemClass.coe_zero]
  | add x y hx hy => simp [map_add, hx, hy]

theorem OMA.solution : type_of% @OMA.S_mo_290260.main := by
  intro R _ G _ _ B _ _ 𝒜 _
  constructor
  · intro b
    constructor
    · intro h
      have h1 := congrArg (evalCoord (0 : G)) h
      rw [evalCoord_coact] at h1
      change (DirectSum.decompose 𝒜 b 0 : B) = (Finsupp.single (0 : G) (1 : R) 0) • b at h1
      simp only [Finsupp.single_eq_same, one_smul] at h1
      rw [← h1]
      exact (DirectSum.decompose 𝒜 b 0).2
    · intro hb
      exact coact_of_mem 𝒜 hb
  · intro hstrong
    choose s hs_mem hs_sum using hstrong
    let invBilin : B →ₗ[R] (G →₀ R) →ₗ[R] (B ⊗[degZeroSubalgebra 𝒜] B) :=
      { toFun := fun a =>
          Finsupp.lsum R fun g =>
            { toFun := fun r =>
                ∑ p ∈ s g, ((r • (a * p.1)) ⊗ₜ[degZeroSubalgebra 𝒜] p.2)
              map_add' := fun r₁ r₂ => by
                simp [add_smul, TensorProduct.add_tmul, Finset.sum_add_distrib]
              map_smul' := fun c r => by
                simp only [RingHom.id_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [TensorProduct.smul_tmul'] }
        map_add' := fun a₁ a₂ => by
          ext g
          simp [add_mul, smul_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          ext g
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lsingle_apply,
            Finsupp.lsum_single, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, one_smul,
            smul_mul_assoc, Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [TensorProduct.smul_tmul'] }
    let inv : (B ⊗[R] (G →₀ R)) →ₗ[R] (B ⊗[degZeroSubalgebra 𝒜] B) :=
      TensorProduct.lift invBilin
    have hinv_tmul : ∀ (a : B) (g : G),
        inv (a ⊗ₜ[R] Finsupp.single g (1 : R)) =
          ∑ p ∈ s g, (a * p.1) ⊗ₜ[degZeroSubalgebra 𝒜] p.2 := by
      intro a g
      simp [inv, invBilin]
    have hleft : Function.LeftInverse inv (galoisMap 𝒜) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction b using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | @homogeneous g x =>
          rw [galoisMap_tmul_of_mem 𝒜 a x.2, hinv_tmul]
          calc ∑ p ∈ s g, ((a * (x : B)) * p.1) ⊗ₜ[degZeroSubalgebra 𝒜] p.2
              = ∑ p ∈ s g, a ⊗ₜ[degZeroSubalgebra 𝒜] (((x : B) * p.1) * p.2) := by
                  refine Finset.sum_congr rfl fun p hp => ?_
                  have hxp : (x : B) * p.1 ∈ 𝒜 0 := by
                    simpa using SetLike.GradedMul.mul_mem x.2 (hs_mem g p hp).1
                  let c : degZeroSubalgebra 𝒜 := ⟨(x : B) * p.1, hxp⟩
                  have h1 : (a * (x : B)) * p.1 = c • a := by
                    change (a * (x : B)) * p.1 = ((x : B) * p.1) * a
                    rw [mul_assoc, mul_comm a]
                  have h2 : ((x : B) * p.1) * p.2 = c • p.2 := rfl
                  rw [h1, h2, TensorProduct.smul_tmul]
            _ = a ⊗ₜ[degZeroSubalgebra 𝒜] (∑ p ∈ s g, ((x : B) * p.1) * p.2) := by
                  rw [← TensorProduct.tmul_sum]
            _ = a ⊗ₜ[degZeroSubalgebra 𝒜] ((x : B) * ∑ p ∈ s g, p.1 * p.2) := by
                  congr 1
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
            _ = a ⊗ₜ[degZeroSubalgebra 𝒜] (x : B) := by
                  rw [hs_sum g, mul_one]
        | add x y hx hy =>
          rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
      | add x y hx hy => simp [map_add, hx, hy]
    have hright : Function.RightInverse inv (galoisMap 𝒜) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a f =>
        induction f using Finsupp.induction_linear with
        | zero => simp
        | single g r =>
          have hs : Finsupp.single g r = r • Finsupp.single g (1 : R) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          have hr : a ⊗ₜ[R] Finsupp.single g r = (r • a) ⊗ₜ[R] Finsupp.single g (1 : R) := by
            rw [hs, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          rw [hr, hinv_tmul, map_sum]
          calc ∑ p ∈ s g, galoisMap 𝒜 (((r • a) * p.1) ⊗ₜ[degZeroSubalgebra 𝒜] p.2)
              = ∑ p ∈ s g, (((r • a) * p.1) * p.2) ⊗ₜ[R] Finsupp.single g (1 : R) := by
                  refine Finset.sum_congr rfl fun p hp =>
                    galoisMap_tmul_of_mem 𝒜 ((r • a) * p.1) (hs_mem g p hp).2
            _ = (∑ p ∈ s g, ((r • a) * p.1) * p.2) ⊗ₜ[R] Finsupp.single g (1 : R) := by
                  rw [← TensorProduct.sum_tmul]
            _ = ((r • a) * ∑ p ∈ s g, p.1 * p.2) ⊗ₜ[R] Finsupp.single g (1 : R) := by
                  congr 1
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
            _ = (r • a) ⊗ₜ[R] Finsupp.single g (1 : R) := by
                  rw [hs_sum g, mul_one]
        | add f₁ f₂ hf₁ hf₂ =>
          rw [TensorProduct.tmul_add, map_add, map_add, hf₁, hf₂]
      | add x y hx hy => simp [map_add, hx, hy]
    exact ⟨hleft.injective, hright.surjective⟩
