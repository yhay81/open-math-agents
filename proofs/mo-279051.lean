import OMAStatements.S_mo_279051
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279051.main := by
  constructor
  · let signHom : ℝˣ →* ℤ :=
      { toFun := fun a ↦ if 0 < (a : ℝ) then 1 else -1
        map_one' := by simp
        map_mul' := fun a b ↦ by
          by_cases ha : 0 < (a : ℝ) <;> by_cases hb : 0 < (b : ℝ)
          · have hmul : 0 < (a : ℝ) * (b : ℝ) := mul_pos ha hb
            simp [ha, hb, hmul]
          · have hbn : (b : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hb) b.ne_zero
            have hmul : ¬ 0 < (a : ℝ) * (b : ℝ) := not_lt.mpr (mul_neg_of_pos_of_neg ha hbn).le
            simp [ha, hb, hmul]
          · have han : (a : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero
            have hmul : ¬ 0 < (a : ℝ) * (b : ℝ) := not_lt.mpr (mul_neg_of_neg_of_pos han hb).le
            simp [ha, hb, hmul]
          · have han : (a : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero
            have hbn : (b : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hb) b.ne_zero
            have hmul : 0 < (a : ℝ) * (b : ℝ) := mul_pos_of_neg_of_neg han hbn
            simp [ha, hb, hmul] }
    let liftR : MonoidAlgebra ℤ ℝˣ →+* ℤ := MonoidAlgebra.liftNCRingHom (Int.castRingHom ℤ) signHom (fun _ _ ↦ mul_comm _ _)
    have hlift_gen : ∀ a : ℝˣ, liftR (OMA.S_mo_279051.wittGen a) = signHom a := by
      intro a
      simp [liftR, OMA.S_mo_279051.wittGen]
    have hker : OMA.S_mo_279051.wittIdeal ℝ ≤ RingHom.ker liftR := by
      unfold OMA.S_mo_279051.wittIdeal
      rw [Ideal.span_le]
      rintro x ((⟨a, s, rfl⟩ | rfl) | ⟨a, b, h, rfl⟩)
      · change liftR _ = 0
        rw [map_sub, hlift_gen, hlift_gen, map_mul, map_mul]
        have hs : signHom s * signHom s = 1 := by
          dsimp [signHom]; split_ifs <;> norm_num
        rw [mul_assoc, hs, mul_one, sub_self]
      · change liftR _ = 0
        rw [map_add, hlift_gen, hlift_gen]
        have h1 : signHom 1 = 1 := by simp [signHom]
        have hm1 : signHom (-1) = -1 := by simp [signHom]
        omega
      · change liftR _ = 0
        rw [map_sub, map_sub, map_add, hlift_gen, hlift_gen, hlift_gen, hlift_gen]
        rw [map_mul, map_mul]
        set c : ℝˣ := Units.mk0 ((a : ℝ) + (b : ℝ)) h
        have hcval : (c : ℝ) = (a : ℝ) + (b : ℝ) := rfl
        by_cases ha : 0 < (a : ℝ) <;> by_cases hb : 0 < (b : ℝ)
        · have hc : 0 < (c : ℝ) := by rw [hcval]; linarith
          dsimp [signHom]; simp [ha, hb, hc]
        · have hbn : (b : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hb) b.ne_zero
          by_cases hc : 0 < (c : ℝ) <;> dsimp [signHom] <;> simp [ha, hb, hc]
        · have han : (a : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero
          by_cases hc : 0 < (c : ℝ) <;> dsimp [signHom] <;> simp [ha, hb, hc]
        · have han : (a : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero
          have hbn : (b : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hb) b.ne_zero
          have hc : ¬ 0 < (c : ℝ) := by rw [hcval]; linarith
          dsimp [signHom]; simp [ha, hb, hc]
    let eHom : OMA.S_mo_279051.WittRing ℝ →+* ℤ := Ideal.Quotient.lift _ liftR hker
    have hsq : ∀ a s : ℝˣ, Ideal.Quotient.mk (OMA.S_mo_279051.wittIdeal ℝ) (OMA.S_mo_279051.wittGen (a * s * s)) =
        Ideal.Quotient.mk (OMA.S_mo_279051.wittIdeal ℝ) (OMA.S_mo_279051.wittGen a) := by
      intro a s
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span (Or.inl (Or.inl ⟨a, s, rfl⟩))
    have hhyp : Ideal.Quotient.mk (OMA.S_mo_279051.wittIdeal ℝ) (OMA.S_mo_279051.wittGen (-1)) =
        -Ideal.Quotient.mk (OMA.S_mo_279051.wittIdeal ℝ) (OMA.S_mo_279051.wittGen 1) := by
      have h0 : Ideal.Quotient.mk (OMA.S_mo_279051.wittIdeal ℝ) (OMA.S_mo_279051.wittGen 1 + OMA.S_mo_279051.wittGen (-1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl (Or.inr rfl)))
      rw [map_add] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hgen_eq : ∀ a : ℝˣ, Ideal.Quotient.mk (OMA.S_mo_279051.wittIdeal ℝ) (OMA.S_mo_279051.wittGen a) =
        ((signHom a : ℤ) : OMA.S_mo_279051.WittRing ℝ) := by
      intro a
      have h1_eq : Ideal.Quotient.mk (OMA.S_mo_279051.wittIdeal ℝ) (OMA.S_mo_279051.wittGen 1) = 1 := by
        change Ideal.Quotient.mk _ (1 : MonoidAlgebra ℤ ℝˣ) = 1
        exact map_one _
      by_cases ha : 0 < (a : ℝ)
      · let s : ℝˣ := Units.mk0 (Real.sqrt (a : ℝ)) (Real.sqrt_ne_zero'.mpr ha)
        have has : a = 1 * s * s := by
          apply Units.ext
          change (a : ℝ) = 1 * Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ)
          rw [one_mul, Real.mul_self_sqrt ha.le]
        rw [has, hsq 1 s, h1_eq]
        dsimp [signHom]; simp
      · have han : (a : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero
        let s : ℝˣ := Units.mk0 (Real.sqrt (-(a : ℝ))) (Real.sqrt_ne_zero'.mpr (by linarith))
        have has : a = (-1) * s * s := by
          apply Units.ext
          change (a : ℝ) = (-1) * Real.sqrt (-(a : ℝ)) * Real.sqrt (-(a : ℝ))
          rw [mul_assoc, Real.mul_self_sqrt (by linarith)]; ring
        rw [has, hsq (-1) s, hhyp, h1_eq]
        have hs2 : 0 < (s : ℝ) * (s : ℝ) := mul_self_pos.mpr s.ne_zero
        dsimp [signHom]; rw [if_neg (by nlinarith)]; simp
    have hsurj : Function.Surjective eHom := fun n ↦ ⟨(n : OMA.S_mo_279051.WittRing ℝ), map_intCast eHom n⟩
    have hleft_inv : ∀ x : OMA.S_mo_279051.WittRing ℝ, ((eHom x : ℤ) : OMA.S_mo_279051.WittRing ℝ) = x := by
      intro x
      induction x using Quotient.inductionOn' with
      | h f =>
        change ((liftR f : ℤ) : OMA.S_mo_279051.WittRing ℝ) = Ideal.Quotient.mk _ f
        induction f using MonoidAlgebra.induction_linear with
        | zero => simp
        | add f g ihf ihg => rw [map_add, Int.cast_add, map_add, ihf, ihg]
        | single a n =>
          have hfn : MonoidAlgebra.single a n = (n : ℤ) • OMA.S_mo_279051.wittGen a := by
            simp [OMA.S_mo_279051.wittGen, MonoidAlgebra.smul_single]
          rw [hfn, zsmul_eq_mul, map_mul, map_intCast, map_mul, map_intCast]
          have hlg : liftR (OMA.S_mo_279051.wittGen a) = signHom a := hlift_gen a
          rw [hlg, hgen_eq a, Int.cast_id]; exact map_mul (Int.castRingHom (OMA.S_mo_279051.WittRing ℝ)) n (signHom a)
    have hinj : Function.Injective eHom := fun x y hxy ↦ by
      rw [← hleft_inv x, ← hleft_inv y, hxy]
    refine ⟨RingEquiv.ofBijective eHom ⟨hinj, hsurj⟩, ?_, ?_⟩
    · change liftR (OMA.S_mo_279051.wittGen 1) = 1
      rw [hlift_gen]; simp [signHom]
    · change liftR (OMA.S_mo_279051.wittGen (-1)) = -1
      rw [hlift_gen]; simp [signHom]
  · let oneHom : ℂˣ →* ZMod 2 :=
      { toFun := fun _ ↦ 1
        map_one' := rfl
        map_mul' := fun _ _ ↦ by simp }
    let liftC : MonoidAlgebra ℤ ℂˣ →+* ZMod 2 := MonoidAlgebra.liftNCRingHom (Int.castRingHom (ZMod 2)) oneHom (fun _ _ ↦ mul_comm _ _)
    have hlift_gen : ∀ a : ℂˣ, liftC (OMA.S_mo_279051.wittGen a) = 1 := by
      intro a
      change MonoidAlgebra.liftNC (Int.castRingHom (ZMod 2)) oneHom (MonoidAlgebra.single a (1 : ℤ)) = 1
      rw [MonoidAlgebra.liftNC_single]
      simp [oneHom]
    have hker : OMA.S_mo_279051.wittIdeal ℂ ≤ RingHom.ker liftC := by
      unfold OMA.S_mo_279051.wittIdeal
      rw [Ideal.span_le]
      rintro x ((⟨a, s, rfl⟩ | rfl) | ⟨a, b, h, rfl⟩)
      · change liftC _ = 0
        rw [map_sub, hlift_gen, hlift_gen, sub_self]
      · change liftC _ = 0
        rw [map_add, hlift_gen, hlift_gen]; decide
      · change liftC _ = 0
        rw [map_sub, map_sub, map_add, hlift_gen, hlift_gen, hlift_gen, hlift_gen]; decide
    let eHom : OMA.S_mo_279051.WittRing ℂ →+* ZMod 2 := Ideal.Quotient.lift _ liftC hker
    have hsq : ∀ a s : ℂˣ, Ideal.Quotient.mk (OMA.S_mo_279051.wittIdeal ℂ) (OMA.S_mo_279051.wittGen (a * s * s)) =
        Ideal.Quotient.mk (OMA.S_mo_279051.wittIdeal ℂ) (OMA.S_mo_279051.wittGen a) := by
      intro a s
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span (Or.inl (Or.inl ⟨a, s, rfl⟩))
    have h1_eq : Ideal.Quotient.mk (OMA.S_mo_279051.wittIdeal ℂ) (OMA.S_mo_279051.wittGen 1) = 1 := by
      change Ideal.Quotient.mk _ (1 : MonoidAlgebra ℤ ℂˣ) = 1
      exact map_one _
    have hex_sq : ∀ a : ℂˣ, ∃ s : ℂˣ, a = 1 * s * s := by
      intro a
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) (by norm_num : 0 < 2)
      have hw_ne : w ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hw
        exact a.ne_zero hw.symm
      refine ⟨Units.mk0 w hw_ne, Units.ext ?_⟩
      change (a : ℂ) = 1 * w * w
      rw [one_mul, ← sq, hw]
    have hgen_eq : ∀ a : ℂˣ, Ideal.Quotient.mk (OMA.S_mo_279051.wittIdeal ℂ) (OMA.S_mo_279051.wittGen a) = 1 := by
      intro a
      obtain ⟨s, hs⟩ := hex_sq a
      rw [hs, hsq 1 s, h1_eq]
    have h2 : (2 : OMA.S_mo_279051.WittRing ℂ) = 0 := by
      have h0 : Ideal.Quotient.mk (OMA.S_mo_279051.wittIdeal ℂ) (OMA.S_mo_279051.wittGen 1 + OMA.S_mo_279051.wittGen (-1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl (Or.inr rfl)))
      rw [map_add, hgen_eq 1, hgen_eq (-1)] at h0
      exact (one_add_one_eq_two (R := OMA.S_mo_279051.WittRing ℂ)).symm.trans h0
    have hsurj : Function.Surjective eHom := fun z ↦ by
      fin_cases z
      · exact ⟨0, map_zero eHom⟩
      · exact ⟨1, map_one eHom⟩
    have hleft_inv : ∀ x : OMA.S_mo_279051.WittRing ℂ, ((eHom x).val : OMA.S_mo_279051.WittRing ℂ) = x := by
      intro x
      induction x using Quotient.inductionOn' with
      | h f =>
        change ((liftC f).val : OMA.S_mo_279051.WittRing ℂ) = Ideal.Quotient.mk _ f
        induction f using MonoidAlgebra.induction_linear with
        | zero => simp
        | add f g ihf ihg =>
          have hval_add : ∀ a b : ZMod 2, (((a + b).val : ℕ) : OMA.S_mo_279051.WittRing ℂ) =
              ((a.val : ℕ) : OMA.S_mo_279051.WittRing ℂ) + ((b.val : ℕ) : OMA.S_mo_279051.WittRing ℂ) := by
            have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
            intro a b
            rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
            · rw [zero_add, ZMod.val_zero, Nat.cast_zero, add_zero]
            · rw [zero_add, ZMod.val_zero, Nat.cast_zero, zero_add]
            · rw [add_zero, ZMod.val_zero, Nat.cast_zero, add_zero]
            · rw [show ((1 : ZMod 2) + 1) = 0 by decide, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one]
              exact (h2.symm.trans (one_add_one_eq_two (R := OMA.S_mo_279051.WittRing ℂ)).symm)
          rw [map_add, hval_add, map_add, ihf, ihg]
        | single a n =>
          have hfn : MonoidAlgebra.single a n = (n : ℤ) • OMA.S_mo_279051.wittGen a := by
            simp [OMA.S_mo_279051.wittGen, MonoidAlgebra.smul_single]
          rw [hfn, zsmul_eq_mul, map_mul, map_intCast, hlift_gen a, mul_one, map_mul, map_intCast, hgen_eq a]
          refine Eq.trans ?_ (mul_one ((n : ℤ) : OMA.S_mo_279051.WittRing ℂ)).symm
          have hval_int : ∀ k : ℤ, (((k : ZMod 2).val : ℕ) : OMA.S_mo_279051.WittRing ℂ) = (k : OMA.S_mo_279051.WittRing ℂ) := by
            intro k
            have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
            have hdiv : k = 2 * (k / 2) + k % 2 := by omega
            have hmod : (k : ZMod 2) = ((k % 2).toNat : ZMod 2) := by
              conv_lhs => rw [hdiv]
              rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
              rcases hrem with hr | hr <;> simp [hr]
            rw [hmod]
            nth_rw 2 [hdiv]
            have h2k : ((2 * (k / 2) : ℤ) : OMA.S_mo_279051.WittRing ℂ) = 0 := by
              have hm := map_mul (Int.castRingHom (OMA.S_mo_279051.WittRing ℂ)) 2 (k / 2)
              change ((2 * (k / 2) : ℤ) : OMA.S_mo_279051.WittRing ℂ) = (Int.castRingHom (OMA.S_mo_279051.WittRing ℂ)) 2 * (Int.castRingHom (OMA.S_mo_279051.WittRing ℂ)) (k / 2) at hm
              rw [hm, show (Int.castRingHom (OMA.S_mo_279051.WittRing ℂ)) 2 = 0 from h2]
              exact MulZeroClass.zero_mul (M₀ := OMA.S_mo_279051.WittRing ℂ) _
            rw [Int.cast_add, h2k, zero_add]
            rcases hrem with hr | hr
            · rw [hr]; change ((0 : ℕ) : OMA.S_mo_279051.WittRing ℂ) = ((0 : ℤ) : OMA.S_mo_279051.WittRing ℂ); simp
            · rw [hr]; change ((1 : ℕ) : OMA.S_mo_279051.WittRing ℂ) = ((1 : ℤ) : OMA.S_mo_279051.WittRing ℂ); simp
          exact hval_int n
    have hinj : Function.Injective eHom := fun x y hxy ↦ by
      rw [← hleft_inv x, ← hleft_inv y, hxy]
    refine ⟨RingEquiv.ofBijective eHom ⟨hinj, hsurj⟩, ?_, ?_⟩
    · change liftC (OMA.S_mo_279051.wittGen 1) = 1
      exact hlift_gen 1
    · change liftC (OMA.S_mo_279051.wittGen (-1)) = 1
      exact hlift_gen (-1)
