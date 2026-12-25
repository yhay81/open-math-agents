import OMAStatements.S_mo_132232
import Mathlib

private lemma cycloEnd_comm {R : Type*} [CommRing R] (p a : ℕ) (f : Polynomial R) :
    OMA.S_mo_132232.cycloEnd R p (OMA.S_mo_132232.cycloEnd R a f) =
    OMA.S_mo_132232.cycloEnd R a (OMA.S_mo_132232.cycloEnd R p f) := by
  have h :
      (OMA.S_mo_132232.cycloEnd R p).comp (OMA.S_mo_132232.cycloEnd R a) =
      (OMA.S_mo_132232.cycloEnd R a).comp (OMA.S_mo_132232.cycloEnd R p) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, OMA.S_mo_132232.cycloEnd,
      Polynomial.aeval_X, map_sub, map_pow, map_add, map_one]
    have h1 : (1 : Polynomial R) + ((1 + Polynomial.X) ^ p - 1) = (1 + Polynomial.X) ^ p := by ring
    have h2 : (1 : Polynomial R) + ((1 + Polynomial.X) ^ a - 1) = (1 + Polynomial.X) ^ a := by ring
    rw [h1, h2, ← pow_mul, ← pow_mul, mul_comm]
  exact congrArg (fun g => g f) h

private lemma diffOp_mul {R : Type*} [CommRing R] (f g : Polynomial R) :
    OMA.S_mo_132232.diffOp R (f * g) =
    OMA.S_mo_132232.diffOp R f * g + f * OMA.S_mo_132232.diffOp R g := by
  unfold OMA.S_mo_132232.diffOp
  rw [Polynomial.derivative_mul]
  ring

private lemma diffOp_cycloEnd {R : Type*} [CommRing R] (m : ℕ) (f : Polynomial R) :
    OMA.S_mo_132232.diffOp R (OMA.S_mo_132232.cycloEnd R m f) =
    (m : Polynomial R) * OMA.S_mo_132232.cycloEnd R m (OMA.S_mo_132232.diffOp R f) := by
  let g : Polynomial R := (1 + Polynomial.X) ^ m - 1
  have hcomp : ∀ h : Polynomial R, OMA.S_mo_132232.cycloEnd R m h = h.comp g := by
    intro h
    unfold OMA.S_mo_132232.cycloEnd
    rw [Polynomial.aeval_def, Polynomial.comp_eq_aeval]
    exact rfl
  unfold OMA.S_mo_132232.diffOp
  rw [hcomp f, hcomp ((1 + Polynomial.X) * Polynomial.derivative f),
    Polynomial.derivative_comp]
  have hdg : Polynomial.derivative g = (m : Polynomial R) * (1 + Polynomial.X) ^ (m - 1) := by
    dsimp [g]
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
      Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_add, mul_one]
    simp
  rw [hdg]
  rcases m with _ | k
  · simp
  · have h1g : (1 + Polynomial.X : Polynomial R) * (1 + Polynomial.X) ^ k = (1 + Polynomial.X) ^ (k + 1) := by
      rw [pow_succ']
    have hcomp_mul : ((1 + Polynomial.X) * Polynomial.derivative f).comp g =
        (1 + g) * (Polynomial.derivative f).comp g := by
      simp [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
    rw [hcomp_mul]
    have hg1 : 1 + g = (1 + Polynomial.X) ^ (k + 1) := by
      dsimp [g]; ring
    rw [hg1, Nat.add_sub_cancel]
    rw [← h1g]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_132232.main := by
  intro R _ p a
  refine ⟨cycloEnd_comm p a, diffOp_mul, diffOp_cycloEnd p, diffOp_cycloEnd a, ?_⟩
  intro M1 M2 _ _ φ1 N1 φ2 N2 h1 h2 x y
  rw [h1 x, h2 y]
  simp only [← natCast_zsmul, smul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul]

