import OMAStatements.S_mo_99670
import Mathlib

open OMA.S_mo_99670

theorem OMA.solution : type_of% @OMA.S_mo_99670.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S _ I
    constructor
    · intro k hk q
      constructor
      · exact Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ k))
      · intro x y hx hy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk (I ^ k) a = 0 at hx
        change Ideal.Quotient.mk (I ^ k) b = 0 at hy
        rw [Ideal.Quotient.eq_zero_iff_mem] at hx hy
        change Ideal.Quotient.mk (I ^ (k + 1)) (a * b) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have hmul : a * b ∈ I ^ k * I ^ k := Ideal.mul_mem_mul hx hy
        rw [← pow_add] at hmul
        exact Ideal.pow_le_pow_right (by omega : k + 1 ≤ k + k) hmul
    · intro n hn
      exact ⟨(Ideal.quotEquivOfEq hn).trans (RingEquiv.quotientBot S)⟩
  · intro K A S R _ _ _ _ _ _ _ π hsq f₀ g hg
    have hdiff_deriv : ∀ g' : A →ₐ[K] S, π.comp g' = f₀ →
        IsAlgDeriv {x : S | π x = 0} g (fun a => g' a - g a) := by
      intro g' hg'
      have hmem : ∀ a : A, π (g' a - g a) = 0 := fun a => by
        rw [map_sub]
        have h1 : π (g' a) = f₀ a := AlgHom.congr_fun hg' a
        have h2 : π (g a) = f₀ a := AlgHom.congr_fun hg a
        rw [h1, h2, sub_self]
      refine ⟨hmem, fun a b => by simp only [map_add]; ring,
        fun k => by simp only [AlgHom.commutes, sub_self], fun a b => ?_⟩
      have hzero : (g' a - g a) * (g' b - g b) = 0 := hsq _ _ (hmem a) (hmem b)
      simp only [map_mul]
      linear_combination hzero
    let toD : {g' : A →ₐ[K] S // π.comp g' = f₀} →
        {d : A → S // IsAlgDeriv {x : S | π x = 0} g d} :=
      fun x => ⟨fun a => x.1 a - g a, hdiff_deriv x.1 x.2⟩
    let fromD : {d : A → S // IsAlgDeriv {x : S | π x = 0} g d} →
        {g' : A →ₐ[K] S // π.comp g' = f₀} :=
      fun y =>
        ⟨{ toFun := fun a => g a + y.1 a
           map_one' := by
             have h1 : y.1 1 = 0 := by simpa using y.2.2.2.1 1
             rw [map_one, h1, add_zero]
           map_mul' := fun a b => by
             have h0 : y.1 a * y.1 b = 0 := hsq _ _ (y.2.1 a) (y.2.1 b)
             rw [map_mul, y.2.2.2.2 a b]
             linear_combination -h0
           map_zero' := by
             have h0 : y.1 0 = 0 := by simpa using y.2.2.2.1 0
             rw [map_zero, h0, add_zero]
           map_add' := fun a b => by rw [map_add, y.2.2.1 a b]; ring
           commutes' := fun k => by rw [y.2.2.2.1 k, add_zero, AlgHom.commutes] },
         by
           apply AlgHom.ext; intro a
           change π (g a + y.1 a) = f₀ a
           rw [map_add, y.2.1 a, add_zero]
           exact AlgHom.congr_fun hg a⟩
    have heq_bij : Nonempty ({g' : A →ₐ[K] S // π.comp g' = f₀} ≃
        {d : A → S // IsAlgDeriv {x : S | π x = 0} g d}) :=
      ⟨{ toFun := toD
         invFun := fromD
         left_inv := fun x => Subtype.ext (AlgHom.ext fun a => by
           change g a + (x.1 a - g a) = x.1 a
           rw [add_comm, sub_add_cancel])
         right_inv := fun y => Subtype.ext (funext fun a => by
           change g a + y.1 a - g a = y.1 a
           rw [add_comm (g a) (y.1 a), add_sub_cancel_right]) }⟩
    refine ⟨heq_bij, ?_⟩
    intro hzero g' hg'
    have hd0 : (fun a => g' a - g a) = 0 := hzero _ (hdiff_deriv g' hg')
    apply AlgHom.ext; intro a
    have ha : g' a - g a = 0 := congrFun hd0 a
    exact sub_eq_zero.mp ha
  · intro G₁ G₀ H₁ H₀ _ _ _ _ f f₀ pG pH hcomm
    constructor
    · intro x hx
      have h : pH (f x) = f₀ (pG x) := DFunLike.congr_fun hcomm x
      rw [h, hx, map_one]
    · intro hinj
      ext x
      simp only [Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_bot]
      constructor
      · rintro ⟨hf, hp⟩
        exact hinj x 1 hp (map_one pG) (hf.trans (map_one f).symm)
      · rintro rfl
        exact ⟨map_one f, map_one pG⟩