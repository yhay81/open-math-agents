import OMAStatements.S_mo_435827
import Mathlib.Data.ZMod.Basic

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_435827.main := by
  refine ⟨?_, ?_⟩
  · intro ℓ A _ hsurj n z
    have hpow : ∀ (k : ℕ) (a : A), ∃ b : A, (ℓ ^ k) • b = a := by
      intro k
      induction k with
      | zero => intro a; exact ⟨a, by simp⟩
      | succ m ih =>
        intro a
        rcases hsurj a with ⟨b, hb⟩
        rcases ih b with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [pow_succ', mul_smul, hc, hb]
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a r =>
      rcases hpow n a with ⟨b, rfl⟩
      rw [← natCast_zsmul, TensorProduct.smul_tmul, natCast_zsmul]
      have hr : (ℓ ^ n) • r = 0 := by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [hr, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  · intro ℓ M _
    refine ⟨?_, ?_⟩
    · intro x n hx
      rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (ℓ : ℤ)), LocalizedModule.mk_eq]
      refine ⟨⟨(ℓ : ℤ) ^ n, n, rfl⟩, ?_⟩
      change ((ℓ : ℤ) ^ n) • ((1 : ℤ) • x) = ((ℓ : ℤ) ^ n) • ((1 : ℤ) • (0 : M))
      rw [one_smul, one_smul, smul_zero]
      have hcast : ((ℓ : ℤ) ^ n) = ((ℓ ^ n : ℕ) : ℤ) := by norm_cast
      rw [hcast, natCast_zsmul, hx]
    · intro N _ f hbij
      have hunit : ∀ s : Submonoid.powers (ℓ : ℤ),
          IsUnit ((algebraMap ℤ (Module.End ℤ N)) (s : ℤ)) := by
        rintro ⟨_, k, rfl⟩
        have h1 : IsUnit ((algebraMap ℤ (Module.End ℤ N)) (ℓ : ℤ)) := by
          rw [Module.End.isUnit_iff]
          exact hbij
        rw [map_pow]
        exact h1.pow k
      let gLin := LocalizedModule.lift (Submonoid.powers (ℓ : ℤ)) f.toIntLinearMap hunit
      have hg_mk : ∀ x : M, gLin (LocalizedModule.mk x 1) = f x := by
        intro x
        change LocalizedModule.lift (Submonoid.powers (ℓ : ℤ)) f.toIntLinearMap hunit
          (LocalizedModule.mk x 1) = f x
        rw [LocalizedModule.lift_mk]
        have h1 : (hunit 1).unit = 1 := Units.ext (by ext y; exact one_smul ℤ y)
        rw [h1]
        rfl
      refine ⟨gLin.toAddMonoidHom, hg_mk, ?_⟩
      · intro g' hg'
        apply AddMonoidHom.ext
        intro z
        induction z using LocalizedModule.induction_on with
        | h m s =>
          have hsmul_mk : (s : ℤ) • LocalizedModule.mk m s =
              LocalizedModule.mk m (1 : Submonoid.powers (ℓ : ℤ)) := by
            have hadd : (s : ℤ) • LocalizedModule.mk m s = LocalizedModule.mk ((s : ℤ) • m) s :=
              ((AddMonoidHom.mk' (fun a : M => LocalizedModule.mk a s) (fun a b => by
                rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
                exact ⟨1, by
                  change (1 : ℤ) • (((s : ℤ) * (s : ℤ)) • (a + b)) =
                    (1 : ℤ) • ((s : ℤ) • ((s : ℤ) • a + (s : ℤ) • b))
                  rw [one_smul, one_smul, smul_add, smul_add, ← mul_smul, ← mul_smul]⟩)).map_zsmul
                (s : ℤ) m).symm
            rw [hadd, LocalizedModule.mk_eq]
            exact ⟨1, by
              change (1 : ℤ) • ((1 : ℤ) • ((s : ℤ) • m)) = (1 : ℤ) • ((s : ℤ) • m)
              rw [one_smul]⟩
          have h1 : (s : ℤ) • g' (LocalizedModule.mk m s) = f m := by
            rw [← map_zsmul, hsmul_mk, hg' m]
          have h2 : (s : ℤ) • gLin.toAddMonoidHom (LocalizedModule.mk m s) = f m := by
            rw [← map_zsmul, hsmul_mk]
            exact hg_mk m
          have hinj : Function.Injective ((algebraMap ℤ (Module.End ℤ N)) (s : ℤ)) :=
            ((Module.End.isUnit_iff _).1 (hunit s)).1
          exact hinj (h1.trans h2.symm)
