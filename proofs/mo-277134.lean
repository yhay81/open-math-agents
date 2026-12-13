import OMAStatements.S_mo_277134
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.TensorProduct.Maps

open scoped TensorProduct
open OMA.S_mo_277134

private lemma isUnit_prime_in_other {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) : IsUnit (p : ℤ_[q]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact hq.out.coprime_iff_not_dvd.mpr ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).not.mpr hpq.symm)

private lemma isUnit_includeLeft_of_mem_nzd {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (x : nonZeroDivisors ℤ_[p]) :
    IsUnit ((Algebra.TensorProduct.includeLeft : ℤ_[p] →ₐ[ℤ] (ℤ_[p] ⊗[ℤ] ℤ_[q])) x.1) := by
  have hx : x.1 ≠ 0 := nonZeroDivisors.ne_zero x.2
  rw [PadicInt.unitCoeff_spec hx, map_mul, map_pow]
  refine IsUnit.mul ((PadicInt.unitCoeff hx).isUnit.map _) (IsUnit.pow _ ?_)
  have hp_eq :
      (Algebra.TensorProduct.includeLeft : ℤ_[p] →ₐ[ℤ] (ℤ_[p] ⊗[ℤ] ℤ_[q])) (p : ℤ_[p]) =
      (Algebra.TensorProduct.includeRight : ℤ_[q] →ₐ[ℤ] (ℤ_[p] ⊗[ℤ] ℤ_[q])) (p : ℤ_[q]) := by
    simp only [map_natCast]
  rw [hp_eq]
  exact (isUnit_prime_in_other hpq).map _

private lemma isUnit_includeRight_of_mem_nzd {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (y : nonZeroDivisors ℤ_[q]) :
    IsUnit ((Algebra.TensorProduct.includeRight : ℤ_[q] →ₐ[ℤ] (ℤ_[p] ⊗[ℤ] ℤ_[q])) y.1) := by
  have hy : y.1 ≠ 0 := nonZeroDivisors.ne_zero y.2
  rw [PadicInt.unitCoeff_spec hy, map_mul, map_pow]
  refine IsUnit.mul ((PadicInt.unitCoeff hy).isUnit.map _) (IsUnit.pow _ ?_)
  have hq_eq :
      (Algebra.TensorProduct.includeRight : ℤ_[q] →ₐ[ℤ] (ℤ_[p] ⊗[ℤ] ℤ_[q])) (q : ℤ_[q]) =
      (Algebra.TensorProduct.includeLeft : ℤ_[p] →ₐ[ℤ] (ℤ_[p] ⊗[ℤ] ℤ_[q])) (q : ℤ_[p]) := by
    simp only [map_natCast]
  rw [hq_eq]
  exact (isUnit_prime_in_other hpq.symm).map _

theorem OMA.solution : type_of% @OMA.S_mo_277134.main := by
  intro p q _ _ hpq
  let iL : ℤ_[p] →ₐ[ℤ] (ℤ_[p] ⊗[ℤ] ℤ_[q]) := Algebra.TensorProduct.includeLeft
  let iR : ℤ_[q] →ₐ[ℤ] (ℤ_[p] ⊗[ℤ] ℤ_[q]) := Algebra.TensorProduct.includeRight
  let fL : ℚ_[p] →+* (ℤ_[p] ⊗[ℤ] ℤ_[q]) :=
    IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (g := iL.toRingHom)
      (isUnit_includeLeft_of_mem_nzd hpq)
  let fR : ℚ_[q] →+* (ℤ_[p] ⊗[ℤ] ℤ_[q]) :=
    IsLocalization.lift (M := nonZeroDivisors ℤ_[q]) (g := iR.toRingHom)
      (isUnit_includeRight_of_mem_nzd hpq)
  let fLa : ℚ_[p] →ₐ[ℤ] (ℤ_[p] ⊗[ℤ] ℤ_[q]) :=
    { fL with commutes' := fun n => by simp }
  let fRa : ℚ_[q] →ₐ[ℤ] (ℤ_[p] ⊗[ℤ] ℤ_[q]) :=
    { fR with commutes' := fun n => by simp }
  let invMap : (ℚ_[p] ⊗[ℤ] ℚ_[q]) →ₐ[ℤ] (ℤ_[p] ⊗[ℤ] ℤ_[q]) :=
    Algebra.TensorProduct.lift fLa fRa (fun _ _ => Commute.all _ _)
  have hleft : invMap.comp (canonMap p q) = AlgHom.id ℤ (ℤ_[p] ⊗[ℤ] ℤ_[q]) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, AlgHom.id_apply, canonMap, Algebra.TensorProduct.map_tmul,
      invMap, Algebra.TensorProduct.lift_tmul]
    have ha : fLa (IsScalarTower.toAlgHom ℤ ℤ_[p] ℚ_[p] a) = a ⊗ₜ[ℤ] (1 : ℤ_[q]) :=
      IsLocalization.lift_eq (M := nonZeroDivisors ℤ_[p]) _ a
    have hb : fRa (IsScalarTower.toAlgHom ℤ ℤ_[q] ℚ_[q] b) = (1 : ℤ_[p]) ⊗ₜ[ℤ] b :=
      IsLocalization.lift_eq (M := nonZeroDivisors ℤ_[q]) _ b
    rw [ha, hb, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hright : (canonMap p q).comp invMap = AlgHom.id ℤ (ℚ_[p] ⊗[ℤ] ℚ_[q]) := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
      ext a
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom,
        AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply,
        invMap, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      have ha : fLa (algebraMap ℤ_[p] ℚ_[p] a) = a ⊗ₜ[ℤ] (1 : ℤ_[q]) :=
        IsLocalization.lift_eq (M := nonZeroDivisors ℤ_[p]) _ a
      rw [ha, canonMap, Algebra.TensorProduct.map_tmul]
      simp
    · apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[q])
      ext b
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.coe_restrictScalars',
        AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply,
        invMap, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      have hb : fRa (algebraMap ℤ_[q] ℚ_[q] b) = (1 : ℤ_[p]) ⊗ₜ[ℤ] b :=
        IsLocalization.lift_eq (M := nonZeroDivisors ℤ_[q]) _ b
      rw [hb, canonMap, Algebra.TensorProduct.map_tmul]
      simp
  exact ⟨Function.LeftInverse.injective (AlgHom.congr_fun hleft),
    Function.RightInverse.surjective (AlgHom.congr_fun hright)⟩
