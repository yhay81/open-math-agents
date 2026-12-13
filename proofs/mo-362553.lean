import OMAStatements.S_mo_362553

-- Problem: Linear action of GL(n, ℤ) on the n-torus ℝ^n / ℤ^n (MathOverflow 362553)
-- Upstream: statements/mo-362553.lean (OMA.S_mo_362553.main)
-- Credit: @yhay81

namespace OMA.P_mo_362553

open OMA.S_mo_362553

private def linearActionHom {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (Fin n → ℝ) →+ (Fin n → ℝ) where
  toFun := linearAction A
  map_zero' := by
    unfold linearAction
    exact Matrix.mulVec_zero _
  map_add' x y := by
    unfold linearAction
    exact Matrix.mulVec_add _ x y

private lemma linearAction_mem_intLattice {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ) {x : Fin n → ℝ} (hx : x ∈ intLattice n) :
    linearAction A x ∈ intLattice n := by
  intro i
  choose k hk using hx
  refine ⟨∑ j : Fin n, A.val i j * k j, ?_⟩
  simp only [linearAction, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum,
    Int.cast_mul, hk]

private lemma linearAction_one {n : ℕ} (x : Fin n → ℝ) :
    linearAction (1 : Matrix.GeneralLinearGroup (Fin n) ℤ) x = x := by
  unfold linearAction
  have h1 : ((1 : Matrix.GeneralLinearGroup (Fin n) ℤ).val.map (Int.cast : ℤ → ℝ)) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  rw [h1, Matrix.one_mulVec]

private lemma linearAction_mul {n : ℕ}
    (A B : Matrix.GeneralLinearGroup (Fin n) ℤ) (x : Fin n → ℝ) :
    linearAction (A * B) x = linearAction A (linearAction B x) := by
  unfold linearAction
  have hm : ((A * B).val.map (Int.cast : ℤ → ℝ)) =
      A.val.map (Int.cast : ℤ → ℝ) * B.val.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hm, Matrix.mulVec_mulVec]

private def torusHom {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    Torus n →+ Torus n :=
  QuotientAddGroup.lift (intLattice n)
    ((QuotientAddGroup.mk' (intLattice n)).comp (linearActionHom A))
    (fun _ hx => (QuotientAddGroup.eq_zero_iff _).mpr (linearAction_mem_intLattice A hx))

private lemma torusHom_mk {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) (x : Fin n → ℝ) :
    torusHom A (QuotientAddGroup.mk x) = QuotientAddGroup.mk (linearAction A x) :=
  rfl

private def torusAut {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    Torus n ≃+ Torus n where
  toFun := torusHom A
  invFun := torusHom A⁻¹
  left_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      simp [torusHom_mk, ← linearAction_mul, linearAction_one]
  right_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      simp [torusHom_mk, ← linearAction_mul, linearAction_one]
  map_add' := (torusHom A).map_add

private lemma torusAut_one {n : ℕ} :
    torusAut (1 : Matrix.GeneralLinearGroup (Fin n) ℤ) = AddEquiv.refl (Torus n) := by
  ext q
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    simp [torusAut, torusHom_mk, linearAction_one]

private lemma torusAut_mul {n : ℕ} (A B : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    torusAut (A * B) = (torusAut B).trans (torusAut A) := by
  ext q
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    simp [torusAut, torusHom_mk, linearAction_mul]

private lemma continuous_linearAction {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    Continuous (linearAction A) := by
  refine continuous_pi fun i => ?_
  unfold linearAction Matrix.mulVec dotProduct
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

end OMA.P_mo_362553

theorem OMA.solution : type_of% @OMA.S_mo_362553.main := by
  intro n
  refine ⟨OMA.P_mo_362553.torusAut, OMA.P_mo_362553.torusAut_one,
    OMA.P_mo_362553.torusAut_mul, fun A x => rfl, fun A => ?_⟩
  rw [Topology.IsQuotientMap.continuous_iff
    (QuotientAddGroup.isQuotientMap_mk (OMA.S_mo_362553.intLattice n))]
  exact continuous_quot_mk.comp (OMA.P_mo_362553.continuous_linearAction A)
