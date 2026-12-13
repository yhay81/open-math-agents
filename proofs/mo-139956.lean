import OMAStatements.S_mo_139956
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

open OMA.S_mo_139956

private lemma defPoly_monic (k : Type) [CommRing k] : (defPoly k).Monic := by
  unfold defPoly
  exact Polynomial.monic_X_pow_sub_C _ (by norm_num)

private lemma root_sq_eq_eps (k : Type) [CommRing k] :
    (AdjoinRoot.root (defPoly k)) ^ 2 = algebraMap (DualNumber k) (DefRing k) DualNumber.eps := by
  have h0 : (defPoly k).eval₂ (AdjoinRoot.of (defPoly k)) (AdjoinRoot.root (defPoly k)) = 0 :=
    AdjoinRoot.eval₂_root (defPoly k)
  unfold defPoly at h0
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
  exact sub_eq_zero.mp h0

theorem OMA.solution : type_of% @OMA.S_mo_139956.main := by
  intro k _
  set A := DualNumber k
  have hmon : (defPoly k).Monic := defPoly_monic k
  have pb : PowerBasis A (DefRing k) := AdjoinRoot.powerBasis' hmon
  have hfree : Module.Free A (DefRing k) := Module.Free.of_basis pb.basis
  have hflat : Module.Flat A (DefRing k) := inferInstance
  have hfin : Module.Finite A (DefRing k) := Module.Finite.of_basis pb.basis
  -- Special fiber B / (ε) ≃+* DualNumber k
  set J : Ideal (DefRing k) :=
    Ideal.span ({algebraMap A (DefRing k) DualNumber.eps} : Set (DefRing k))
  have hepsJ : Ideal.Quotient.mk J (algebraMap A (DefRing k) DualNumber.eps) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hrootJ2 : (Ideal.Quotient.mk J (AdjoinRoot.root (defPoly k))) ^ 2 = 0 := by
    rw [← map_pow, root_sq_eq_eps, hepsJ]
  have hfiber : Nonempty ((DefRing k ⧸ J) ≃+* DualNumber k) := by
    let ι0 : A →+* DualNumber k :=
      (TrivSqZeroExt.inlHom k k).comp (TrivSqZeroExt.fstHom k k k).toRingHom
    have hφ0 : (defPoly k).eval₂ ι0 (DualNumber.eps : DualNumber k) = 0 := by
      unfold defPoly
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sq,
        DualNumber.eps_mul_eps]
      change (0 : DualNumber k) - TrivSqZeroExt.inl (DualNumber.eps : DualNumber k).fst = 0
      rw [DualNumber.fst_eps, TrivSqZeroExt.inl_zero, sub_self]
    let φ1 : DefRing k →+* DualNumber k := AdjoinRoot.lift ι0 (DualNumber.eps : DualNumber k) hφ0
    have hφ1_ker : J ≤ RingHom.ker φ1 := by
      rw [Ideal.span_le]
      rintro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change φ1 (AdjoinRoot.of (defPoly k) DualNumber.eps) = 0
      rw [AdjoinRoot.lift_of]
      simp [ι0, DualNumber.fst_eps]
    let fwd : (DefRing k ⧸ J) →+* DualNumber k := Ideal.Quotient.lift J φ1 hφ1_ker
    let inlQ : k →+* (DefRing k ⧸ J) :=
      ((Ideal.Quotient.mk J).comp (algebraMap A (DefRing k))).comp (TrivSqZeroExt.inlHom k k)
    let rQ : DefRing k ⧸ J := Ideal.Quotient.mk J (AdjoinRoot.root (defPoly k))
    let bwd : DualNumber k →+* (DefRing k ⧸ J) :=
      { toFun := fun z => inlQ z.fst + inlQ z.snd * rQ
        map_one' := by
          simp only [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, map_one, map_zero, zero_mul,
            add_zero]
        map_zero' := by
          simp only [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, map_zero, zero_mul, add_zero]
        map_add' := fun z₁ z₂ => by
          simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]
          ring
        map_mul' := fun z₁ z₂ => by
          have hfst : (z₁ * z₂).fst = z₁.fst * z₂.fst := rfl
          have hsnd : (z₁ * z₂).snd = z₁.fst * z₂.snd + z₁.snd * z₂.fst := by
            change z₁.fst • z₂.snd + MulOpposite.op z₂.fst • z₁.snd = _
            simp [smul_eq_mul, mul_comm]
          rw [hfst, hsnd, map_mul, map_add, map_mul, map_mul]
          have hr2 : rQ * rQ = 0 := by rw [← sq]; exact hrootJ2
          calc
            inlQ z₁.fst * inlQ z₂.fst + (inlQ z₁.fst * inlQ z₂.snd + inlQ z₁.snd * inlQ z₂.fst) * rQ
                = (inlQ z₁.fst + inlQ z₁.snd * rQ) * (inlQ z₂.fst + inlQ z₂.snd * rQ) -
                    inlQ z₁.snd * inlQ z₂.snd * (rQ * rQ) := by ring
            _ = (inlQ z₁.fst + inlQ z₁.snd * rQ) * (inlQ z₂.fst + inlQ z₂.snd * rQ) := by
                  rw [hr2, mul_zero, sub_zero] }
    have hright : Function.RightInverse bwd fwd := by
      intro z
      change fwd (inlQ z.fst + inlQ z.snd * rQ) = z
      rw [map_add, map_mul]
      have h1 : ∀ c : k, fwd (inlQ c) = TrivSqZeroExt.inl c := fun c => by
        change φ1 (AdjoinRoot.of (defPoly k) (TrivSqZeroExt.inl c)) = TrivSqZeroExt.inl c
        rw [AdjoinRoot.lift_of]
        simp [ι0]
      have h2 : fwd rQ = DualNumber.eps := by
        change φ1 (AdjoinRoot.root (defPoly k)) = DualNumber.eps
        exact AdjoinRoot.lift_root hφ0
      rw [h1, h1, h2]
      apply TrivSqZeroExt.ext
      · change z.fst + z.snd * 0 = z.fst; ring
      · change 0 + (z.snd * 1 + 0 * 0) = z.snd; ring
    have hleft : Function.LeftInverse bwd fwd := by
      have hcomp : bwd.comp fwd = RingHom.id (DefRing k ⧸ J) := by
        apply Ideal.Quotient.ringHom_ext
        apply AdjoinRoot.ringHom_ext
        · ext c
          · change bwd (fwd (inlQ c)) = inlQ c
            have hfwd_c : fwd (inlQ c) = TrivSqZeroExt.inl c := by
              change φ1 (AdjoinRoot.of (defPoly k) (TrivSqZeroExt.inl c)) = TrivSqZeroExt.inl c
              rw [AdjoinRoot.lift_of]
              simp [ι0]
            rw [hfwd_c]
            change inlQ (TrivSqZeroExt.inl c : DualNumber k).fst +
                inlQ (TrivSqZeroExt.inl c : DualNumber k).snd * rQ = inlQ c
            simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, map_zero, zero_mul, add_zero]
          · change bwd (fwd (Ideal.Quotient.mk J (algebraMap A (DefRing k) DualNumber.eps))) =
              Ideal.Quotient.mk J (algebraMap A (DefRing k) DualNumber.eps)
            rw [hepsJ, map_zero, map_zero]
        · change bwd (fwd rQ) = rQ
          have h2 : fwd rQ = DualNumber.eps := AdjoinRoot.lift_root hφ0
          rw [h2]
          change inlQ (DualNumber.eps : DualNumber k).fst +
              inlQ (DualNumber.eps : DualNumber k).snd * rQ = rQ
          rw [DualNumber.fst_eps, DualNumber.snd_eps, map_zero, map_one, zero_add, one_mul]
      intro q
      exact RingHom.congr_fun hcomp q
    exact ⟨{ fwd with invFun := bwd, left_inv := hleft, right_inv := hright }⟩
  -- Non-isomorphism: ε has a square root in DefRing k but not in DualNumber A
  have hnotiso : IsEmpty (DefRing k ≃ₐ[A] DualNumber A) := by
    refine ⟨fun e => ?_⟩
    set z : DualNumber A := e (AdjoinRoot.root (defPoly k))
    have hz2 : z ^ 2 = algebraMap A (DualNumber A) DualNumber.eps := by
      calc
        z ^ 2 = e ((AdjoinRoot.root (defPoly k)) ^ 2) := (map_pow e _ 2).symm
        _ = e (algebraMap A (DefRing k) DualNumber.eps) := by rw [root_sq_eq_eps]
        _ = algebraMap A (DualNumber A) DualNumber.eps := e.commutes _
    have hfst : (z.fst) ^ 2 = (DualNumber.eps : DualNumber k) := by
      have h := congrArg TrivSqZeroExt.fst hz2
      rw [sq] at h
      change (z * z).fst = (TrivSqZeroExt.inl (DualNumber.eps : DualNumber k) : DualNumber A).fst at h
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, ← sq] at h
      exact h
    have hc0 : (z.fst).fst ^ 2 = 0 := by
      have h := congrArg TrivSqZeroExt.fst hfst
      rw [sq] at h
      rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, ← sq] at h
      exact h
    have hc0' : (z.fst).fst = 0 := sq_eq_zero_iff.mp hc0
    have hsnd : ((z.fst) ^ 2).snd = 1 := by
      have h := congrArg TrivSqZeroExt.snd hfst
      rw [DualNumber.snd_eps] at h
      exact h
    have hsnd0 : ((z.fst) ^ 2).snd = 0 := by
      rw [sq]
      change (z.fst).fst • (z.fst).snd + MulOpposite.op (z.fst).fst • (z.fst).snd = 0
      simp [hc0']
    exact zero_ne_one (hsnd0.symm.trans hsnd)
  exact ⟨hfree, hflat, hfin, hfiber, hnotiso⟩
