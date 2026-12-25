import OMAStatements.S_mo_317089
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317089.main := by
  intro p q hp hq hpq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  let crt : ZMod (p * q) ≃+* ZMod p × ZMod q := ZMod.chineseRemainder hcop
  let f1 : ZMod (p * q) →+* ZMod p := ZMod.castHom (dvd_mul_right p q) (ZMod p)
  let f2 : ZMod (p * q) →+* ZMod q := ZMod.castHom (dvd_mul_left q p) (ZMod q)
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hcrt1 : ∀ x : ZMod (p * q), (crt x).1 = f1 x := fun x ↦ by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]; rfl
  have hcrt2 : ∀ x : ZMod (p * q), (crt x).2 = f2 x := fun x ↦ by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]; rfl
  let M1 : Matrix (Fin 2) (Fin 2) (ZMod (p * q)) →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    f1.mapMatrix.toMonoidHom
  let M2 : Matrix (Fin 2) (Fin 2) (ZMod (p * q)) →* Matrix (Fin 2) (Fin 2) (ZMod q) :=
    f2.mapMatrix.toMonoidHom
  let eMat : Matrix (Fin 2) (Fin 2) (ZMod (p * q)) ≃+*
      Matrix (Fin 2) (Fin 2) (ZMod p) × Matrix (Fin 2) (Fin 2) (ZMod q) :=
    { toFun := fun A ↦ (f1.mapMatrix A, f2.mapMatrix A)
      invFun := fun P ↦ Matrix.of fun i j ↦ crt.symm (P.1 i j, P.2 i j)
      left_inv := fun A ↦ by
        ext i j
        change crt.symm (f1 (A i j), f2 (A i j)) = A i j
        rw [← hcrt1, ← hcrt2]
        exact crt.symm_apply_apply (A i j)
      right_inv := fun P ↦ by
        apply Prod.ext <;> ext i j
        · change f1 (crt.symm (P.1 i j, P.2 i j)) = P.1 i j
          rw [← hcrt1, crt.apply_symm_apply]
        · change f2 (crt.symm (P.1 i j, P.2 i j)) = P.2 i j
          rw [← hcrt2, crt.apply_symm_apply]
      map_mul' := fun A B ↦ Prod.ext (map_mul f1.mapMatrix A B) (map_mul f2.mapMatrix A B)
      map_add' := fun A B ↦ Prod.ext (map_add f1.mapMatrix A B) (map_add f2.mapMatrix A B) }
  let e : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p * q)) ≃*
      Matrix.GeneralLinearGroup (Fin 2) (ZMod p) × Matrix.GeneralLinearGroup (Fin 2) (ZMod q) :=
    { toFun := fun g ↦ (Units.map M1 g, Units.map M2 g)
      invFun := fun P ↦
        ⟨eMat.symm (P.1.1, P.2.1), eMat.symm (P.1.inv, P.2.inv),
          by rw [← map_mul]; change eMat.symm (P.1.1 * P.1.inv, P.2.1 * P.2.inv) = 1; rw [P.1.val_inv, P.2.val_inv]; exact map_one eMat.symm,
          by rw [← map_mul]; change eMat.symm (P.1.inv * P.1.1, P.2.inv * P.2.1) = 1; rw [P.1.inv_val, P.2.inv_val]; exact map_one eMat.symm⟩
      left_inv := fun g ↦ Units.ext (eMat.symm_apply_apply g.1)
      right_inv := fun P ↦ Prod.ext
        (Units.ext (congrArg Prod.fst (eMat.apply_symm_apply (P.1.1, P.2.1))))
        (Units.ext (congrArg Prod.snd (eMat.apply_symm_apply (P.1.1, P.2.1))))
      map_mul' := fun g h ↦ Prod.ext (map_mul (Units.map M1) g h) (map_mul (Units.map M2) g h) }
  refine ⟨e, fun g ↦ ?_⟩
  have hd1 : Matrix.det (e g).1.1 = f1 (Matrix.det g.1) := (RingHom.map_det f1 g.1).symm
  have hd2 : Matrix.det (e g).2.1 = f2 (Matrix.det g.1) := (RingHom.map_det f2 g.1).symm
  refine ⟨hd1, hd2, ?_⟩
  rw [hd1, hd2]
  constructor
  · intro h; rw [h]; exact ⟨by rw [map_neg, map_one], by rw [map_neg, map_one]⟩
  · rintro ⟨h1, h2⟩
    apply crt.injective
    apply Prod.ext
    · rw [hcrt1, h1, hcrt1, map_neg, map_one]
    · rw [hcrt2, h2, hcrt2, map_neg, map_one]
