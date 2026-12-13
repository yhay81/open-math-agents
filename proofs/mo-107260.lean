import OMAStatements.S_mo_107260
import Mathlib.Algebra.Group.Equiv.Basic

open OMA.S_mo_107260

theorem OMA.solution : type_of% @OMA.S_mo_107260.main := by
  intro F _ n hn
  let i₀ : Fin n := ⟨0, by omega⟩
  have hmem : ∀ A : Matrix.GeneralLinearGroup (Fin n) F,
      A ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F) ↔
        ∃ c : Fˣ, A.1 = (c : F) • (1 : Matrix (Fin n) (Fin n) F) := by
    intro A
    constructor
    · intro hA
      have hcomm : ∀ i j : Fin n, i ≠ j → ∀ a : Fin n,
          A.1 a i = if a = i then A.1 j j else 0 := by
        intro i j hij a
        let E : Matrix (Fin n) (Fin n) F := Matrix.of fun r s => if r = i ∧ s = j then 1 else 0
        have hE2 : E * E = 0 := by
          ext r s
          simp only [E, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k = j
          · subst hk
            have hne : k ≠ i := hij.symm
            simp [hne]
          · simp [hk]
        let T : Matrix.GeneralLinearGroup (Fin n) F :=
          ⟨1 + E, 1 - E,
            by rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hE2]; abel,
            by rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hE2]; abel⟩
        have hAT : A * T = T * A := (Subgroup.mem_center_iff.1 hA T).symm
        have hAT1 : A.1 * (1 + E) = (1 + E) * A.1 := congrArg Units.val hAT
        have hAE : A.1 * E = E * A.1 := by
          rw [mul_add, add_mul, mul_one, one_mul] at hAT1
          exact add_left_cancel hAT1
        have hentry := congrFun (congrFun hAE a) j
        simp only [E, Matrix.mul_apply, Matrix.of_apply] at hentry
        by_cases hai : a = i <;> simp [hai] at hentry ⊢ <;> exact hentry
      have hA_eq : A.1 = (A.1 i₀ i₀) • (1 : Matrix (Fin n) (Fin n) F) := by
        ext a b
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          by_cases ha0 : a = i₀
          · rw [ha0]
          · have := hcomm a i₀ ha0 a
            simpa using this
        · simp only [hab, ↓reduceIte]
          exact hcomm b a (Ne.symm hab) a |> fun h => by simpa [hab] using h
      have hc_ne : A.1 i₀ i₀ ≠ 0 := by
        intro hc0
        have hA0 : A.1 = 0 := by rw [hA_eq, hc0, zero_smul]
        have h1 : (A * A⁻¹).1 = (1 : Matrix (Fin n) (Fin n) F) := congrArg Units.val (mul_inv_cancel A)
        rw [Units.val_mul, hA0, zero_mul] at h1
        have h2 := congrFun (congrFun h1 i₀) i₀
        simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h2
        exact zero_ne_one h2
      exact ⟨Units.mk0 (A.1 i₀ i₀) hc_ne, hA_eq⟩
    · rintro ⟨c, hc⟩
      rw [Subgroup.mem_center_iff]
      intro B
      ext i j
      simp only [Units.val_mul, hc, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  refine ⟨hmem, ⟨?_⟩⟩
  let φ : Fˣ →* Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F) :=
    { toFun := fun c =>
        ⟨⟨(c : F) • (1 : Matrix (Fin n) (Fin n) F), (c⁻¹ : Fˣ).1 • (1 : Matrix (Fin n) (Fin n) F),
          by rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Units.mul_inv, one_smul],
          by rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Units.inv_mul, one_smul]⟩,
         (hmem _).2 ⟨c, rfl⟩⟩
      map_one' := by ext i j; simp
      map_mul' := fun c d => by
        ext i j
        simp
        ring }
  have hbij : Function.Bijective φ := by
    constructor
    · intro c d hcd
      have h1 : (φ c).1.1 i₀ i₀ = (φ d).1.1 i₀ i₀ :=
        congrFun (congrFun (congrArg (fun x => x.1.1) hcd) i₀) i₀
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] at h1
      exact Units.ext h1
    · rintro ⟨A, hA⟩
      obtain ⟨c, hc⟩ := (hmem A).1 hA
      refine ⟨c, ?_⟩
      ext i j
      simp [φ, hc]
  exact (MulEquiv.ofBijective φ hbij).symm
