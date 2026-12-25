import OMAStatements.S_mo_426217
import Mathlib

open OMA.S_mo_426217
open scoped TensorProduct

namespace OMAMo426217Proof

variable {k : Type} [Field k] (q : kˣ)

private lemma qmul_qi : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma qi_mul_q : ((q⁻¹ : kˣ) : k) * (q : k) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

private lemma qsub_ne (hq : (q : k) ^ 2 ≠ 1) : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by
  intro h
  apply hq
  have he : (q : k) = ((q⁻¹ : kˣ) : k) := sub_eq_zero.mp h
  rw [sq, show (q : k) * (q : k) = (q : k) * ((q⁻¹ : kˣ) : k) from congr_arg ((q : k) * ·) he, qmul_qi q]

private lemma uq_neg_mul (a b : UqSL2 k q) : (-a) * b = -(a * b) := neg_mul a b
private lemma uq_mul_neg (a b : UqSL2 k q) : a * (-b) = -(a * b) := mul_neg a b
private lemma uq_neg_neg (a : UqSL2 k q) : -(-a) = a := neg_neg a
private lemma uq_smul_neg (r : k) (a : UqSL2 k q) : r • (-a) = -(r • a) := smul_neg r a
private lemma uq_neg_smul (r : k) (a : UqSL2 k q) : (-r) • a = -(r • a) := neg_smul r a

private lemma r_K_Ki : uqGen q .K * uqGen q .Ki = 1 := by
  simpa [uqGen, map_mul, map_one] using RingQuot.mkAlgHom_rel k (UqRel.K_Ki (k := k) (q := q))
private lemma r_Ki_K : uqGen q .Ki * uqGen q .K = 1 := by
  simpa [uqGen, map_mul, map_one] using RingQuot.mkAlgHom_rel k (UqRel.Ki_K (k := k) (q := q))
private lemma r_KE : uqGen q .K * uqGen q .E = (q : k) ^ 2 • (uqGen q .E * uqGen q .K) := by
  simpa [uqGen, map_mul, map_smul] using RingQuot.mkAlgHom_rel k (UqRel.KE (k := k) (q := q))
private lemma r_KF : uqGen q .K * uqGen q .F = ((q⁻¹ : kˣ) : k) ^ 2 • (uqGen q .F * uqGen q .K) := by
  simpa [uqGen, map_mul, map_smul] using RingQuot.mkAlgHom_rel k (UqRel.KF (k := k) (q := q))
private lemma r_EF : uqGen q .E * uqGen q .F - uqGen q .F * uqGen q .E =
    ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (uqGen q .K - uqGen q .Ki) := by
  simpa [uqGen, map_sub, map_mul, map_smul] using RingQuot.mkAlgHom_rel k (UqRel.EF (k := k) (q := q))

private lemma q2_qi2 : (q : k) ^ 2 * ((q⁻¹ : kˣ) : k) ^ 2 = 1 := by
  rw [← mul_pow, qmul_qi q, one_pow]

private lemma qi2_q2 : ((q⁻¹ : kˣ) : k) ^ 2 * (q : k) ^ 2 = 1 := by
  rw [← mul_pow, qi_mul_q q, one_pow]

private lemma r_KiE : uqGen q .Ki * uqGen q .E = ((q⁻¹ : kˣ) : k) ^ 2 • (uqGen q .E * uqGen q .Ki) := by
  have h := congr_arg (fun x => ((q⁻¹ : kˣ) : k) ^ 2 • (uqGen q .Ki * x * uqGen q .Ki)) (r_KE q)
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, qi2_q2 q, one_smul] at h
  rw [show uqGen q .Ki * (uqGen q .K * uqGen q .E) * uqGen q .Ki =
        (uqGen q .Ki * uqGen q .K) * (uqGen q .E * uqGen q .Ki) by simp only [mul_assoc],
      r_Ki_K q, one_mul,
      show uqGen q .Ki * (uqGen q .E * uqGen q .K) * uqGen q .Ki =
        uqGen q .Ki * uqGen q .E * (uqGen q .K * uqGen q .Ki) by simp only [mul_assoc],
      r_K_Ki q, mul_one] at h
  exact h.symm

private lemma r_KiF : uqGen q .Ki * uqGen q .F = (q : k) ^ 2 • (uqGen q .F * uqGen q .Ki) := by
  have h := congr_arg (fun x => (q : k) ^ 2 • (uqGen q .Ki * x * uqGen q .Ki)) (r_KF q)
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, q2_qi2 q, one_smul] at h
  rw [show uqGen q .Ki * (uqGen q .K * uqGen q .F) * uqGen q .Ki =
        (uqGen q .Ki * uqGen q .K) * (uqGen q .F * uqGen q .Ki) by simp only [mul_assoc],
      r_Ki_K q, one_mul,
      show uqGen q .Ki * (uqGen q .F * uqGen q .K) * uqGen q .Ki =
        uqGen q .Ki * uqGen q .F * (uqGen q .K * uqGen q .Ki) by simp only [mul_assoc],
      r_K_Ki q, mul_one] at h
  exact h.symm

private lemma uq_hom_ext {A : Type} [Ring A] [Algebra k A] {f g : UqSL2 k q →ₐ[k] A}
    (h : ∀ x : Gen, f (uqGen q x) = g (uqGen q x)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  exact h x

private lemma mk_ε :
    ∃ ε : UqSL2 k q →ₐ[k] k,
      ε (uqGen q .E) = 0 ∧ ε (uqGen q .F) = 0 ∧ ε (uqGen q .K) = 1 ∧ ε (uqGen q .Ki) = 1 := by
  let f : Gen → k := fun g => match g with | .E => 0 | .F => 0 | .K => 1 | .Ki => 1
  let ε : UqSL2 k q →ₐ[k] k := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, by
    intro a b hab; cases hab <;> simp [f]⟩
  refine ⟨ε, ?_, ?_, ?_, ?_⟩
  all_goals exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

private lemma mk_Δ :
    ∃ Δ : UqSL2 k q →ₐ[k] UqSL2 k q ⊗[k] UqSL2 k q,
      Δ (uqGen q .E) = uqGen q .E ⊗ₜ[k] uqGen q .K + 1 ⊗ₜ[k] uqGen q .E ∧
      Δ (uqGen q .F) = uqGen q .F ⊗ₜ[k] 1 + uqGen q .Ki ⊗ₜ[k] uqGen q .F ∧
      Δ (uqGen q .K) = uqGen q .K ⊗ₜ[k] uqGen q .K ∧
      Δ (uqGen q .Ki) = uqGen q .Ki ⊗ₜ[k] uqGen q .Ki := by
  let E := uqGen q .E; let F := uqGen q .F; let K := uqGen q .K; let Ki := uqGen q .Ki
  let f : Gen → UqSL2 k q ⊗[k] UqSL2 k q := fun g =>
    match g with
    | .E => E ⊗ₜ[k] K + 1 ⊗ₜ[k] E
    | .F => F ⊗ₜ[k] 1 + Ki ⊗ₜ[k] F
    | .K => K ⊗ₜ[k] K
    | .Ki => Ki ⊗ₜ[k] Ki
  let Δ : UqSL2 k q →ₐ[k] UqSL2 k q ⊗[k] UqSL2 k q := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, by
    intro a b hab
    cases hab
    · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, f, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.one_def]
      rw [show K * Ki = 1 from r_K_Ki q]
    · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, f, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.one_def]
      rw [show Ki * K = 1 from r_Ki_K q]
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, f, mul_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        TensorProduct.smul_tmul', smul_add]
      rw [show K * E = (q : k) ^ 2 • (E * K) from r_KE q, ← TensorProduct.smul_tmul]
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, f, mul_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        TensorProduct.smul_tmul', smul_add]
      rw [show K * F = ((q⁻¹ : kˣ) : k) ^ 2 • (F * K) from r_KF q,
        show K * Ki = 1 from r_K_Ki q, show Ki * K = 1 from r_Ki_K q, ← TensorProduct.smul_tmul]
    · simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, f, mul_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hmid : (E * Ki) ⊗ₜ[k] (K * F) = (Ki * E) ⊗ₜ[k] (F * K) := by
        have h1 : E * Ki = (q : k) ^ 2 • (Ki * E) := by
          have := congr_arg (fun x => (q : k) ^ 2 • x) (r_KiE q)
          simp only [smul_smul, q2_qi2 q, one_smul] at this; exact this.symm
        have h2 : F * K = (q : k) ^ 2 • (K * F) := by
          have := congr_arg (fun x => (q : k) ^ 2 • x) (r_KF q)
          simp only [smul_smul, q2_qi2 q, one_smul] at this; exact this.symm
        rw [h1, h2, TensorProduct.smul_tmul]
      rw [hmid]
      calc ((E * F) ⊗ₜ[k] K + F ⊗ₜ[k] E + ((Ki * E) ⊗ₜ[k] (F * K) + Ki ⊗ₜ[k] (E * F))) -
            ((F * E) ⊗ₜ[k] K + (Ki * E) ⊗ₜ[k] (F * K) + (F ⊗ₜ[k] E + Ki ⊗ₜ[k] (F * E)))
          = (E * F - F * E) ⊗ₜ[k] K + Ki ⊗ₜ[k] (E * F - F * E) := by
              simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
        _ = ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (K ⊗ₜ[k] K - Ki ⊗ₜ[k] Ki) := by
              rw [show E * F - F * E = ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (K - Ki) from r_EF q,
                ← TensorProduct.smul_tmul',
                TensorProduct.tmul_smul, ← smul_add]
              congr 1
              simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
              abel⟩
  refine ⟨Δ, ?_, ?_, ?_, ?_⟩
  all_goals exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

private lemma mk_S :
    ∃ S : UqSL2 k q →ₐ[k] (UqSL2 k q)ᵐᵒᵖ,
      MulOpposite.unop (S (uqGen q .E)) = -(uqGen q .E * uqGen q .Ki) ∧
      MulOpposite.unop (S (uqGen q .F)) = -(uqGen q .K * uqGen q .F) ∧
      MulOpposite.unop (S (uqGen q .K)) = uqGen q .Ki ∧
      MulOpposite.unop (S (uqGen q .Ki)) = uqGen q .K := by
  let E := uqGen q .E; let F := uqGen q .F; let K := uqGen q .K; let Ki := uqGen q .Ki
  let f : Gen → (UqSL2 k q)ᵐᵒᵖ := fun g =>
    MulOpposite.op <| match g with
    | .E => -(E * Ki) | .F => -(K * F) | .K => Ki | .Ki => K
  let S : UqSL2 k q →ₐ[k] (UqSL2 k q)ᵐᵒᵖ := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, by
    intro a b hab
    apply MulOpposite.unop_injective
    cases hab
    · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, f, MulOpposite.unop_mul,
        MulOpposite.unop_one, MulOpposite.unop_op]
      exact r_K_Ki q
    · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, f, MulOpposite.unop_mul,
        MulOpposite.unop_one, MulOpposite.unop_op]
      exact r_Ki_K q
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, f,
        MulOpposite.unop_mul, MulOpposite.unop_smul, MulOpposite.unop_op,
        uq_neg_mul, uq_mul_neg, uq_smul_neg]
      congr 1
      have h' := congr_arg (fun x => (q : k) ^ 2 • x)
        (show Ki * E * Ki = ((q⁻¹ : kˣ) : k) ^ 2 • (E * Ki * Ki) by rw [r_KiE q, smul_mul_assoc])
      simp only [smul_smul, q2_qi2 q, one_smul] at h'
      change E * Ki * Ki = (q : k) ^ 2 • (Ki * (E * Ki))
      rw [← mul_assoc Ki E Ki]
      exact h'.symm
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, f,
        MulOpposite.unop_mul, MulOpposite.unop_smul, MulOpposite.unop_op,
        uq_neg_mul, uq_mul_neg, uq_smul_neg]
      congr 1
      calc K * F * Ki = (((q⁻¹ : kˣ) : k) ^ 2 • (F * K)) * Ki := by rw [r_KF q]
        _ = ((q⁻¹ : kˣ) : k) ^ 2 • (F * (K * Ki)) := by rw [smul_mul_assoc, mul_assoc]
        _ = ((q⁻¹ : kˣ) : k) ^ 2 • F := by rw [r_K_Ki q, mul_one]
        _ = ((q⁻¹ : kˣ) : k) ^ 2 • ((Ki * K) * F) := by rw [r_Ki_K q, one_mul]
        _ = ((q⁻¹ : kˣ) : k) ^ 2 • (Ki * (K * F)) := by rw [mul_assoc]
    · simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, f,
        MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_smul, MulOpposite.unop_op,
        uq_neg_mul, uq_mul_neg, uq_neg_neg]
      have h1 : K * F * (E * Ki) = K * (F * E) * Ki := by simp only [mul_assoc]
      have h2 : E * Ki * (K * F) = E * F := by
        calc E * Ki * (K * F) = E * (Ki * K) * F := by simp only [mul_assoc]
          _ = E * F := by rw [r_Ki_K q, mul_one]
      have h3 : K * (F * E) * Ki = F * E := by
        calc K * (F * E) * Ki = (K * F) * (E * Ki) := by simp only [mul_assoc]
          _ = (((q⁻¹ : kˣ) : k) ^ 2 • (F * K)) * (E * Ki) := by rw [r_KF q]
          _ = ((q⁻¹ : kˣ) : k) ^ 2 • (F * (K * E) * Ki) := by
              rw [smul_mul_assoc]; simp only [mul_assoc]
          _ = ((q⁻¹ : kˣ) : k) ^ 2 • (F * ((q : k) ^ 2 • (E * K)) * Ki) := by rw [r_KE q]
          _ = (((q⁻¹ : kˣ) : k) ^ 2 * (q : k) ^ 2) • (F * E * (K * Ki)) := by
              simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
          _ = F * E := by rw [qi2_q2 q, one_smul, r_K_Ki q, mul_one]
      rw [h1, h2, h3, show F * E - E * F = -(E * F - F * E) by abel, r_EF q,
        ← uq_smul_neg, show -(uqGen q .K - uqGen q .Ki) = Ki - K by abel]⟩
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  all_goals exact congr_arg MulOpposite.unop ((RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

private lemma main_k (hq : (q : k) ^ 2 ≠ 1) :
    ∃ (ε : UqSL2 k q →ₐ[k] k)
      (Δ : UqSL2 k q →ₐ[k] TensorProduct k (UqSL2 k q) (UqSL2 k q))
      (S : UqSL2 k q →ₐ[k] (UqSL2 k q)ᵐᵒᵖ),
      ε (uqGen q .E) = 0 ∧ ε (uqGen q .F) = 0 ∧ ε (uqGen q .K) = 1 ∧ ε (uqGen q .Ki) = 1 ∧
      Δ (uqGen q .E) = uqGen q .E ⊗ₜ[k] uqGen q .K + 1 ⊗ₜ[k] uqGen q .E ∧
      Δ (uqGen q .F) = uqGen q .F ⊗ₜ[k] 1 + uqGen q .Ki ⊗ₜ[k] uqGen q .F ∧
      Δ (uqGen q .K) = uqGen q .K ⊗ₜ[k] uqGen q .K ∧
      Δ (uqGen q .Ki) = uqGen q .Ki ⊗ₜ[k] uqGen q .Ki ∧
      MulOpposite.unop (S (uqGen q .E)) = -(uqGen q .E * uqGen q .Ki) ∧
      MulOpposite.unop (S (uqGen q .F)) = -(uqGen q .K * uqGen q .F) ∧
      MulOpposite.unop (S (uqGen q .K)) = uqGen q .Ki ∧
      MulOpposite.unop (S (uqGen q .Ki)) = uqGen q .K ∧
      (∀ x : UqSL2 k q, TensorProduct.assoc k _ _ _ ((Algebra.TensorProduct.map Δ (AlgHom.id k _)) (Δ x)) =
        (Algebra.TensorProduct.map (AlgHom.id k _) Δ) (Δ x)) ∧
      (∀ x : UqSL2 k q,
        Algebra.TensorProduct.lid k _ ((Algebra.TensorProduct.map ε (AlgHom.id k _)) (Δ x)) = x ∧
        Algebra.TensorProduct.rid k k _ ((Algebra.TensorProduct.map (AlgHom.id k _) ε) (Δ x)) = x) ∧
      (let sLin : UqSL2 k q →ₗ[k] UqSL2 k q := (MulOpposite.opLinearEquiv k).symm.toLinearMap.comp S.toLinearMap
       (∀ g : Gen,
         LinearMap.mul' k (UqSL2 k q) (TensorProduct.map sLin LinearMap.id (Δ (uqGen q g))) =
           algebraMap k _ (ε (uqGen q g)) ∧
         LinearMap.mul' k (UqSL2 k q) (TensorProduct.map LinearMap.id sLin (Δ (uqGen q g))) =
           algebraMap k _ (ε (uqGen q g))) ∧
       (∀ x : UqSL2 k q, sLin (sLin x) = uqGen q .K * x * uqGen q .Ki) ∧
       sLin (sLin (uqGen q .E)) = (q : k) ^ 2 • uqGen q .E ∧
       sLin (sLin (uqGen q .F)) = (((q⁻¹ : kˣ) : k) ^ 2) • uqGen q .F ∧
       qCasimir q = uqGen q .E * uqGen q .F +
         (((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ ^ 2) • (((q⁻¹ : kˣ) : k) • uqGen q .K + (q : k) • uqGen q .Ki) ∧
       (∀ x : UqSL2 k q, qCasimir q * x = x * qCasimir q) ∧
       uqGen q .E ≠ 0 ∧ uqGen q .K ≠ uqGen q .Ki ∧
       ((q : k) ^ 4 ≠ 1 → sLin (sLin (uqGen q .E)) ≠ uqGen q .E)) := by
  let E := uqGen q .E; let F := uqGen q .F; let K := uqGen q .K; let Ki := uqGen q .Ki
  obtain ⟨ε, hεE, hεF, hεK, hεKi⟩ := mk_ε q
  obtain ⟨Δ, hΔE, hΔF, hΔK, hΔKi⟩ := mk_Δ q
  obtain ⟨S, hSE, hSF, hSK, hSKi⟩ := mk_S q
  refine ⟨ε, Δ, S, hεE, hεF, hεK, hεKi, hΔE, hΔF, hΔK, hΔKi, hSE, hSF, hSK, hSKi, ?_, ?_, ?_⟩
  · intro x
    let lhs := (Algebra.TensorProduct.assoc k k k (UqSL2 k q) (UqSL2 k q) (UqSL2 k q)).toAlgHom.comp
      ((Algebra.TensorProduct.map Δ (AlgHom.id k _)).comp Δ)
    let rhs := (Algebra.TensorProduct.map (AlgHom.id k _) Δ).comp Δ
    change lhs x = rhs x
    obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k (UqRel k q) x
    induction p using FreeAlgebra.induction with
    | grade0 r =>
      have hl : lhs (RingQuot.mkAlgHom k (UqRel k q) (algebraMap k _ r)) = algebraMap k _ r := by
        rw [AlgHom.commutes, AlgHom.commutes]
      have hr : rhs (RingQuot.mkAlgHom k (UqRel k q) (algebraMap k _ r)) = algebraMap k _ r := by
        rw [AlgHom.commutes, AlgHom.commutes]
      rw [hl, hr]
    | grade1 g =>
      cases g
      · change Algebra.TensorProduct.assoc k k k (UqSL2 k q) (UqSL2 k q) (UqSL2 k q) (Algebra.TensorProduct.map Δ (AlgHom.id k (UqSL2 k q)) (Δ E)) =
          Algebra.TensorProduct.map (AlgHom.id k (UqSL2 k q)) Δ (Δ E)
        simp only [E, hΔE, map_add, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, map_one, hΔK, Algebra.TensorProduct.one_def,
          Algebra.TensorProduct.assoc_tmul,
          TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
      · change Algebra.TensorProduct.assoc k k k (UqSL2 k q) (UqSL2 k q) (UqSL2 k q) (Algebra.TensorProduct.map Δ (AlgHom.id k (UqSL2 k q)) (Δ F)) =
          Algebra.TensorProduct.map (AlgHom.id k (UqSL2 k q)) Δ (Δ F)
        simp only [F, hΔF, map_add, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, map_one, hΔKi, Algebra.TensorProduct.one_def,
          Algebra.TensorProduct.assoc_tmul,
          TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
      · change Algebra.TensorProduct.assoc k k k (UqSL2 k q) (UqSL2 k q) (UqSL2 k q) (Algebra.TensorProduct.map Δ (AlgHom.id k (UqSL2 k q)) (Δ K)) =
          Algebra.TensorProduct.map (AlgHom.id k (UqSL2 k q)) Δ (Δ K)
        simp [K, hΔK]
      · change Algebra.TensorProduct.assoc k k k (UqSL2 k q) (UqSL2 k q) (UqSL2 k q) (Algebra.TensorProduct.map Δ (AlgHom.id k (UqSL2 k q)) (Δ Ki)) =
          Algebra.TensorProduct.map (AlgHom.id k (UqSL2 k q)) Δ (Δ Ki)
        simp [Ki, hΔKi]
    | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
    | mul a b iha ihb => rw [map_mul, map_mul, map_mul, iha, ihb]
  · have hL : (Algebra.TensorProduct.lid k (UqSL2 k q)).toAlgHom.comp
        ((Algebra.TensorProduct.map ε (AlgHom.id k _)).comp Δ) = AlgHom.id k _ := by
      apply uq_hom_ext q; intro g; cases g <;> simp [hΔE, hΔF, hΔK, hΔKi, hεE, hεF, hεK, hεKi]
    have hR : (Algebra.TensorProduct.rid k k (UqSL2 k q)).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k _) ε).comp Δ) = AlgHom.id k _ := by
      apply uq_hom_ext q; intro g; cases g <;> simp [hΔE, hΔF, hΔK, hΔKi, hεE, hεF, hεK, hεKi]
    intro x; exact ⟨AlgHom.congr_fun hL x, AlgHom.congr_fun hR x⟩
  · dsimp only
    let sLin : UqSL2 k q →ₗ[k] UqSL2 k q := (MulOpposite.opLinearEquiv k).symm.toLinearMap.comp S.toLinearMap
    have hs_one : sLin 1 = 1 := by change MulOpposite.unop (S 1) = 1; simp
    have hs_mul : ∀ a b : UqSL2 k q, sLin (a * b) = sLin b * sLin a := fun a b => by
      change MulOpposite.unop (S (a * b)) = MulOpposite.unop (S b) * MulOpposite.unop (S a)
      simp [map_mul]
    have hs_E : sLin E = -(E * Ki) := hSE
    have hs_F : sLin F = -(K * F) := hSF
    have hs_K : sLin K = Ki := hSK
    have hs_Ki : sLin Ki = K := hSKi
    have hS2 : ∀ x : UqSL2 k q, sLin (sLin x) = K * x * Ki := by
      let φ : UqSL2 k q →ₐ[k] UqSL2 k q :=
        { toFun := fun x => sLin (sLin x)
          map_one' := by simp [hs_one]
          map_mul' := fun a b => by rw [hs_mul, hs_mul]
          map_zero' := by simp only [map_zero]
          map_add' := fun a b => by simp only [map_add]
          commutes' := fun r => by
            change MulOpposite.unop (S (MulOpposite.unop (S (algebraMap k _ r)))) = _
            simp }
      let ψ : UqSL2 k q →ₐ[k] UqSL2 k q :=
        { toFun := fun x => K * x * Ki
          map_one' := by rw [mul_one]; exact r_K_Ki q
          map_mul' := fun a b => by
            calc K * (a * b) * Ki = K * a * (Ki * K) * b * Ki := by
                  rw [r_Ki_K q, mul_one]; simp only [mul_assoc]
              _ = (K * a * Ki) * (K * b * Ki) := by simp only [mul_assoc]
          map_zero' := by simp
          map_add' := fun a b => by simp only [mul_add, add_mul]
          commutes' := fun r => by
            simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one]
            rw [show K * Ki = 1 from r_K_Ki q] }
      have heq : φ = ψ := by
        apply uq_hom_ext q; intro g; cases g
        · change sLin (sLin E) = K * E * Ki
          rw [hs_E, map_neg, hs_mul, hs_Ki, hs_E, uq_mul_neg, uq_neg_neg, mul_assoc]
        · change sLin (sLin F) = K * F * Ki
          rw [hs_F, map_neg, hs_mul, hs_K, hs_F, uq_neg_mul, uq_neg_neg]
        · change sLin (sLin K) = K * K * Ki
          rw [hs_K, hs_Ki, mul_assoc, r_K_Ki q, mul_one]
        · change sLin (sLin Ki) = K * Ki * Ki
          rw [hs_Ki, hs_K, r_K_Ki q, one_mul]
      intro x; exact AlgHom.congr_fun heq x
    have hS2E : sLin (sLin E) = (q : k) ^ 2 • E := by
      rw [hS2 E, r_KE q, smul_mul_assoc, mul_assoc, r_K_Ki q, mul_one]
    have hS2F : sLin (sLin F) = ((q⁻¹ : kˣ) : k) ^ 2 • F := by
      rw [hS2 F, r_KF q, smul_mul_assoc, mul_assoc, r_K_Ki q, mul_one]
    have hCas_eq : qCasimir q = E * F +
        (((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ ^ 2) • (((q⁻¹ : kˣ) : k) • K + (q : k) • Ki) := by
      have hFE : F * E = E * F - ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (K - Ki) := by
        rw [← r_EF q]; abel
      simp only [qCasimir]
      set d := ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹
      have hsub_id : d • (K - Ki) = d ^ 2 • (((q : k) - ((q⁻¹ : kˣ) : k)) • (K - Ki)) := by
        rw [smul_smul, sq, mul_assoc, inv_mul_cancel₀ (qsub_ne q hq), mul_one]
      have hadd : (-d) • (K - Ki) + d ^ 2 • ((q : k) • K + ((q⁻¹ : kˣ) : k) • Ki) =
          d ^ 2 • (((q⁻¹ : kˣ) : k) • K + (q : k) • Ki) := by
        rw [uq_neg_smul, hsub_id, ← uq_smul_neg, ← smul_add]
        congr 1
        simp only [sub_smul, smul_sub]
        abel
      calc uqGen q .F * uqGen q .E + d ^ 2 • ((q : k) • uqGen q .K + ((q⁻¹ : kˣ) : k) • uqGen q .Ki)
          = E * F - d • (K - Ki) + d ^ 2 • ((q : k) • K + ((q⁻¹ : kˣ) : k) • Ki) := by
              rw [show uqGen q .F * uqGen q .E = F * E from rfl, hFE]
        _ = E * F + ((-d) • (K - Ki) + d ^ 2 • ((q : k) • K + ((q⁻¹ : kˣ) : k) • Ki)) := by
              rw [uq_neg_smul]; abel
        _ = E * F + d ^ 2 • (((q⁻¹ : kˣ) : k) • K + (q : k) • Ki) := by rw [hadd]
    have hCas_cent : ∀ x : UqSL2 k q, qCasimir q * x = x * qCasimir q := by
      let C := qCasimir q
      have hCK : K * C = C * K := by
        simp only [C, qCasimir, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
        congr 1
        · calc K * (F * E) = (K * F) * E := by rw [mul_assoc]
            _ = (((q⁻¹ : kˣ) : k) ^ 2 • (F * K)) * E := by rw [r_KF q]
            _ = ((q⁻¹ : kˣ) : k) ^ 2 • (F * (K * E)) := by rw [smul_mul_assoc, mul_assoc]
            _ = ((q⁻¹ : kˣ) : k) ^ 2 • (F * ((q : k) ^ 2 • (E * K))) := by rw [r_KE q]
            _ = F * E * K := by simp only [mul_smul_comm, smul_smul, qi2_q2 q, one_smul, mul_assoc]
        · congr 1
          rw [show uqGen q .K = K from rfl, show uqGen q .Ki = Ki from rfl,
            show K * Ki = 1 from r_K_Ki q, show Ki * K = 1 from r_Ki_K q]
      have hCKi : Ki * C = C * Ki := by
        have := congr_arg (fun z => Ki * z * Ki) hCK
        rw [show Ki * (K * C) * Ki = (Ki * K) * (C * Ki) by simp only [mul_assoc],
          r_Ki_K q, one_mul,
          show Ki * (C * K) * Ki = Ki * C * (K * Ki) by simp only [mul_assoc],
          r_K_Ki q, mul_one] at this
        exact this.symm
      have hCE : C * E = E * C := by
        have hLHS : C * E = F * E * E + (((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ ^ 2) •
            (((q : k) * (q : k) ^ 2) • (E * K) + (((q⁻¹ : kˣ) : k) * ((q⁻¹ : kˣ) : k) ^ 2) • (E * Ki)) := by
          dsimp only [C, qCasimir]
          simp only [add_mul, smul_mul_assoc]
          rw [show K * E = (q : k) ^ 2 • (E * K) from r_KE q,
            show Ki * E = ((q⁻¹ : kˣ) : k) ^ 2 • (E * Ki) from r_KiE q]
          simp only [smul_smul]; rfl
        have hRHS : E * C = E * F * E + (((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ ^ 2) •
            ((q : k) • (E * K) + ((q⁻¹ : kˣ) : k) • (E * Ki)) := by
          dsimp only [C, qCasimir]
          simp only [mul_add, mul_smul_comm, mul_assoc]; rfl
        rw [hLHS, hRHS]
        have hEFE : E * F * E = F * E * E + ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (K * E - Ki * E) := by
          rw [show E * F * E = (E * F - F * E) * E + F * E * E by rw [sub_mul]; abel,
            show E * F - F * E = ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (K - Ki) from r_EF q,
            smul_mul_assoc, sub_mul, add_comm]
        rw [hEFE, show K * E = (q : k) ^ 2 • (E * K) from r_KE q,
          show Ki * E = ((q⁻¹ : kˣ) : k) ^ 2 • (E * Ki) from r_KiE q]
        set d := ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹
        have hs : d * ((q : k) - ((q⁻¹ : kˣ) : k)) = 1 := inv_mul_cancel₀ (qsub_ne q hq)
        have hqq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := qmul_qi q
        have hcoeffK : d * ((q : k) ^ 2) + d ^ 2 * (q : k) = d ^ 2 * ((q : k) * (q : k) ^ 2) := by
          linear_combination -d * (q : k) ^ 2 * hs - d ^ 2 * (q : k) * hqq
        have hcoeffKi : -(d * ((q⁻¹ : kˣ) : k) ^ 2) + d ^ 2 * ((q⁻¹ : kˣ) : k) =
            d ^ 2 * (((q⁻¹ : kˣ) : k) * ((q⁻¹ : kˣ) : k) ^ 2) := by
          linear_combination d * ((q⁻¹ : kˣ) : k) ^ 2 * hs - d ^ 2 * ((q⁻¹ : kˣ) : k) * hqq
        have h1 : d • ((q : k) ^ 2 • (E * K)) + d ^ 2 • ((q : k) • (E * K)) =
            d ^ 2 • (((q : k) * (q : k) ^ 2) • (E * K)) := by
          rw [smul_smul, smul_smul, smul_smul, ← add_smul, hcoeffK]
        have h2 : d ^ 2 • (((q⁻¹ : kˣ) : k) • (E * Ki)) -
            d • (((q⁻¹ : kˣ) : k) ^ 2 • (E * Ki)) =
            d ^ 2 • ((((q⁻¹ : kˣ) : k) * ((q⁻¹ : kˣ) : k) ^ 2) • (E * Ki)) := by
          rw [smul_smul, smul_smul, smul_smul, ← sub_smul, ← hcoeffKi]; congr 1; ring
        simp only [smul_add, smul_sub, ← h1, ← h2]; abel
      have hCF : C * F = F * C := by
        have hLHS : C * F = E * F * F + (((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ ^ 2) •
            ((((q⁻¹ : kˣ) : k) * ((q⁻¹ : kˣ) : k) ^ 2) • (F * K) + ((q : k) * (q : k) ^ 2) • (F * Ki)) := by
          dsimp only [C]; rw [hCas_eq]; simp only [add_mul, smul_mul_assoc]
          rw [show K * F = ((q⁻¹ : kˣ) : k) ^ 2 • (F * K) from r_KF q,
            show Ki * F = (q : k) ^ 2 • (F * Ki) from r_KiF q]
          simp only [smul_smul]
        have hRHS : F * C = F * E * F + (((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ ^ 2) •
            (((q⁻¹ : kˣ) : k) • (F * K) + (q : k) • (F * Ki)) := by
          dsimp only [C]; rw [hCas_eq]; simp only [mul_add, mul_smul_comm, mul_assoc]
        rw [hLHS, hRHS]
        have hEFF : E * F * F = F * E * F + ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (K * F - Ki * F) := by
          rw [show E * F * F = (E * F - F * E) * F + F * E * F by rw [sub_mul]; abel,
            show E * F - F * E = ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (K - Ki) from r_EF q,
            smul_mul_assoc, sub_mul, add_comm]
        rw [hEFF, show K * F = ((q⁻¹ : kˣ) : k) ^ 2 • (F * K) from r_KF q,
          show Ki * F = (q : k) ^ 2 • (F * Ki) from r_KiF q]
        set d := ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹
        have hs : d * ((q : k) - ((q⁻¹ : kˣ) : k)) = 1 := inv_mul_cancel₀ (qsub_ne q hq)
        have hqq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := qmul_qi q
        have hcoeffK : d * ((q⁻¹ : kˣ) : k) ^ 2 + d ^ 2 * (((q⁻¹ : kˣ) : k) * ((q⁻¹ : kˣ) : k) ^ 2) = d ^ 2 * ((q⁻¹ : kˣ) : k) := by
          linear_combination -d * ((q⁻¹ : kˣ) : k) ^ 2 * hs + d ^ 2 * ((q⁻¹ : kˣ) : k) * hqq
        have hcoeffKi : -(d * (q : k) ^ 2) + d ^ 2 * ((q : k) * (q : k) ^ 2) = d ^ 2 * (q : k) := by
          linear_combination d * (q : k) ^ 2 * hs + d ^ 2 * (q : k) * hqq
        have h1 : d • (((q⁻¹ : kˣ) : k) ^ 2 • (F * K)) +
            d ^ 2 • ((((q⁻¹ : kˣ) : k) * ((q⁻¹ : kˣ) : k) ^ 2) • (F * K)) =
            d ^ 2 • (((q⁻¹ : kˣ) : k) • (F * K)) := by
          rw [smul_smul, smul_smul, smul_smul, ← add_smul, hcoeffK]
        have h2 : d ^ 2 • (((q : k) * (q : k) ^ 2) • (F * Ki)) -
            d • ((q : k) ^ 2 • (F * Ki)) =
            d ^ 2 • ((q : k) • (F * Ki)) := by
          rw [smul_smul, smul_smul, smul_smul, ← sub_smul, ← hcoeffKi]; congr 1; ring
        simp only [smul_add, smul_sub, ← h1, ← h2]; abel
      have hcent_eq : ∀ x : UqSL2 k q, C * x = x * C := by
        intro x
        obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k (UqRel k q) x
        induction p using FreeAlgebra.induction with
        | grade0 r =>
          rw [AlgHom.commutes]; exact (Algebra.commutes r C).symm
        | grade1 g =>
          change C * uqGen q g = uqGen q g * C
          cases g
          · exact hCE
          · exact hCF
          · exact hCK.symm
          · exact hCKi.symm
        | add a b iha ihb =>
          rw [map_add, mul_add, add_mul, iha, ihb]
        | mul a b iha ihb =>
          rw [map_mul, ← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
      exact hcent_eq
    -- Standard 2D representation for non-triviality
    let mk2 (a b c d : k) : Matrix (Fin 2) (Fin 2) k :=
      Matrix.of fun r s => match r, s with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
    have hm : ∀ (a b c d e f g h : k), mk2 a b c d * mk2 e f g h =
        mk2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
      intro a b c d e f g h; ext r s; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> rfl
    let ρf : Gen → Matrix (Fin 2) (Fin 2) k := fun g =>
      match g with
      | .E => mk2 0 1 0 0
      | .F => mk2 0 0 1 0
      | .K => mk2 (q : k) 0 0 ((q⁻¹ : kˣ) : k)
      | .Ki => mk2 ((q⁻¹ : kˣ) : k) 0 0 (q : k)
    let ρ : UqSL2 k q →ₐ[k] Matrix (Fin 2) (Fin 2) k := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k ρf, by
      intro a b hab
      cases hab <;> simp only [map_mul, map_sub, map_smul, map_one, FreeAlgebra.lift_ι_apply, ρf, hm]
      · ext r s; fin_cases r <;> fin_cases s <;> simp [mk2]
      · ext r s; fin_cases r <;> fin_cases s <;> simp [mk2]
      · ext r s; fin_cases r <;> fin_cases s <;> simp [mk2, sq]
      · ext r s; fin_cases r <;> fin_cases s <;> simp [mk2, sq]
      · ext r s; fin_cases r <;> fin_cases s <;>
          simp [mk2, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (by simpa [Units.val_inv_eq_inv_val] using qsub_ne q hq)]
        · rw [show (q : k)⁻¹ - (q : k) = -((q : k) - (q : k)⁻¹) by ring,
            mul_neg, inv_mul_cancel₀ (by simpa [Units.val_inv_eq_inv_val] using qsub_ne q hq)]⟩
    have hρE : ρ E = mk2 0 1 0 0 := (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
    have hρK : ρ K = mk2 (q : k) 0 0 ((q⁻¹ : kˣ) : k) := (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
    have hρKi : ρ Ki = mk2 ((q⁻¹ : kˣ) : k) 0 0 (q : k) := (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
    have hEne : E ≠ 0 := fun h => by
      have := congr_fun (congr_fun (by rw [← hρE, h, map_zero] : mk2 0 1 0 0 = 0) 0) 1
      simp [mk2] at this
    have hKKine : K ≠ Ki := fun h => by
      have := congr_fun (congr_fun (by rw [← hρK, h, hρKi] : mk2 (q : k) 0 0 ((q⁻¹ : kˣ) : k) = mk2 ((q⁻¹ : kˣ) : k) 0 0 (q : k)) 0) 0
      simp [mk2, Units.val_inv_eq_inv_val] at this
      exact qsub_ne q hq (by rw [Units.val_inv_eq_inv_val]; exact sub_eq_zero.mpr this)
    refine ⟨?_, hS2, hS2E, hS2F, hCas_eq, hCas_cent, hEne, hKKine, ?_⟩
    · intro g; cases g
      · simp only [hΔE, hεE, map_zero, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.mul'_apply]
        change sLin E * K + sLin 1 * E = 0 ∧ E * sLin K + 1 * sLin E = 0
        rw [hs_E, hs_one, hs_K, uq_neg_mul, mul_assoc, r_Ki_K q, mul_one, one_mul, one_mul,
          neg_add_cancel, add_neg_cancel]; exact ⟨rfl, rfl⟩
      · simp only [hΔF, hεF, map_zero, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.mul'_apply]
        change sLin F * 1 + sLin Ki * F = 0 ∧ F * sLin 1 + Ki * sLin F = 0
        rw [hs_F, hs_one, hs_Ki, uq_mul_neg, mul_one, mul_one, ← mul_assoc, r_Ki_K q, one_mul,
          neg_add_cancel, add_neg_cancel]; exact ⟨rfl, rfl⟩
      · simp only [hΔK, hεK, map_one, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply]
        change sLin K * K = 1 ∧ K * sLin K = 1
        rw [hs_K]; exact ⟨r_Ki_K q, r_K_Ki q⟩
      · simp only [hΔKi, hεKi, map_one, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply]
        change sLin Ki * Ki = 1 ∧ Ki * sLin Ki = 1
        rw [hs_Ki]; exact ⟨r_K_Ki q, r_Ki_K q⟩
    · intro hq4 h
      rw [hS2E] at h
      have hρ := congr_arg ρ h
      rw [map_smul, hρE] at hρ
      have h01 := congr_fun (congr_fun hρ 0) 1
      simp [mk2] at h01
      rcases h01 with h1 | hm1
      · exact hq (by rw [h1]; simp)
      · exact hq (by rw [hm1]; simp)

end OMAMo426217Proof

theorem OMA.solution : type_of% @OMA.S_mo_426217.main :=
  fun _ _ q hq => OMAMo426217Proof.main_k q hq
