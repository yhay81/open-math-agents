import OMAStatements.S_mo_363709
import Mathlib

open OMA.S_mo_363709

section Helpers

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {vK : K → ℝ}

private lemma abs_toFun_nonneg (x : RealAn K A vK) (f : A) : 0 ≤ |x.toFun f| := abs_nonneg _

private lemma abs_toFun_zero (x : RealAn K A vK) : |x.toFun 0| = 0 := by simp [x.map_zero]

private lemma abs_toFun_one (x : RealAn K A vK) : |x.toFun 1| = 1 := by simp [x.map_one]

private lemma abs_toFun_mul (x : RealAn K A vK) (f g : A) :
    |x.toFun (f * g)| = |x.toFun f| * |x.toFun g| := by
  rw [x.map_mul, abs_mul]

private lemma toFun_neg (x : RealAn K A vK) (f : A) : x.toFun (-f) = -x.toFun f := by
  have h1 : x.toFun (-1) = -1 := by
    have hsq : x.toFun (-1) * x.toFun (-1) = 1 := by
      rw [← x.map_mul]; norm_num; exact x.map_one
    have hsum : x.toFun (-1) + 1 = 0 ∨ x.toFun (-1) - 1 = 0 := by
      have : (x.toFun (-1) + 1) * (x.toFun (-1) - 1) = 0 := by linarith
      exact mul_eq_zero.mp this
    rcases hsum with h | h
    · linarith
    · exfalso
      have hpos : x.toFun (-1) = 1 := by linarith
      have h0 : 1 ≤ x.toFun (1 + -1) := by
        calc (1 : ℝ) = min (x.toFun 1) (x.toFun (-1)) := by rw [x.map_one, hpos, min_self]
          _ ≤ x.toFun (1 + -1) := x.min_le_add 1 (-1)
      rw [add_neg_cancel, x.map_zero] at h0
      norm_num at h0
  calc x.toFun (-f) = x.toFun ((-1) * f) := by ring_nf
    _ = x.toFun (-1) * x.toFun f := x.map_mul (-1) f
    _ = -x.toFun f := by rw [h1]; ring

private lemma toFun_sub_le (x : RealAn K A vK) (f g : A) :
    |x.toFun (f + g)| ≤ max |x.toFun f| |x.toFun g| := by
  apply abs_le.mpr
  refine ⟨?_, ?_⟩
  · have h := x.min_le_add f g
    have : -max |x.toFun f| |x.toFun g| ≤ min (x.toFun f) (x.toFun g) :=
      le_min (by linarith [neg_abs_le (x.toFun f), le_max_left |x.toFun f| |x.toFun g|])
             (by linarith [neg_abs_le (x.toFun g), le_max_right |x.toFun f| |x.toFun g|])
    linarith
  · have h := x.add_le_max f g
    have : max (x.toFun f) (x.toFun g) ≤ max |x.toFun f| |x.toFun g| :=
      max_le (le_trans (le_abs_self _) (le_max_left _ _))
             (le_trans (le_abs_self _) (le_max_right _ _))
    linarith

private lemma abs_toFun_add_le (x : RealAn K A vK) (f g : A) :
    |x.toFun (f + g)| ≤ |x.toFun f| + |x.toFun g| :=
  (toFun_sub_le x f g).trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _)))

private lemma support_isPrime (x : RealAn K A vK) :
    ({f : A | x.toFun f = 0} : Set A) |> fun S => ∃ I : Ideal A, I.IsPrime ∧ (I : Set A) = S := by
  let I : Ideal A :=
    { carrier := {f : A | x.toFun f = 0}
      zero_mem' := x.map_zero
      add_mem' := fun {f g} hf hg => by
        change x.toFun (f + g) = 0
        apply le_antisymm
        · calc x.toFun (f + g) ≤ max (x.toFun f) (x.toFun g) := x.add_le_max f g
            _ = 0 := by simp [Set.mem_ofPred_eq.mp hf, Set.mem_ofPred_eq.mp hg]
        · calc (0 : ℝ) = min (x.toFun f) (x.toFun g) := by
                simp [Set.mem_ofPred_eq.mp hf, Set.mem_ofPred_eq.mp hg]
            _ ≤ x.toFun (f + g) := x.min_le_add f g
      smul_mem' := fun c {f} hf => by
        change x.toFun (c * f) = 0
        rw [x.map_mul, Set.mem_ofPred_eq.mp hf, mul_zero] }
  refine ⟨I, ⟨?_, fun {f g} hfg => ?_⟩, rfl⟩
  · intro htop
    have h1 : (1 : A) ∈ I := by rw [htop]; trivial
    have : (1 : ℝ) = 0 := by rw [← x.map_one]; exact h1
    norm_num at this
  · change x.toFun (f * g) = 0 at hfg
    rw [x.map_mul] at hfg
    exact mul_eq_zero.mp hfg

private structure FiberData {K A : Type} [Field K] [CommRing A] [Algebra K A] {vK : K → ℝ}
    (x : RealAn K A vK) where
  H : Type
  inst : NormedField H
  complete : @CompleteSpace H inst.toUniformSpace
  ι : A →+* H
  norm_ι : ∀ f, @norm H inst.toNorm (ι f) = |x.toFun f|
  dense : @DenseRange H inst.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    (A × A) (fun p => @HDiv.hDiv H H H _ (ι p.1) (ι p.2))

private lemma exists_valueFields (K A : Type) [Field K] [CommRing A] [Algebra K A] (vK : K → ℝ) :
    Nonempty (ValueFields K A vK) := by
  have hbuild : ∀ x : RealAn K A vK, Nonempty (FiberData x) := by
    intro x
    obtain ⟨p, hp, hp_eq⟩ := support_isPrime x
    have : p.IsPrime := hp
    let F := FractionRing (A ⧸ p)
    let j : A →+* F := (algebraMap (A ⧸ p) F).comp (Ideal.Quotient.mk p)
    have habs_F : ∃ v : F → ℝ,
        (∀ f : A, v (j f) = |x.toFun f|) ∧
        (∀ a : F, 0 ≤ v a) ∧
        (∀ a : F, v a = 0 ↔ a = 0) ∧
        (∀ a b : F, v (a * b) = v a * v b) ∧
        (∀ a b : F, v (a + b) ≤ max (v a) (v b)) ∧
        (∀ a : F, ∃ f g : A, g ∉ p ∧ a = j f / j g) := by
      let q_val : (A ⧸ p) → ℝ := Quotient.lift (fun f => |x.toFun f|) fun f g hfg => by
        have hsub : f - g ∈ p := by
          have h := QuotientAddGroup.leftRel_apply.mp hfg
          simpa [sub_eq_add_neg, add_comm] using p.neg_mem h
        have hx0 : x.toFun (f - g) = 0 := by
          have : f - g ∈ (p : Set A) := hsub
          rwa [hp_eq] at this
        have hle1 : |x.toFun f| ≤ |x.toFun g| := by
          have := toFun_sub_le x (f - g) g
          simpa [hx0] using this
        have hle2 : |x.toFun g| ≤ |x.toFun f| := by
          have hx0' : x.toFun (g - f) = 0 := by
            rw [show g - f = -(f - g) by ring, toFun_neg, hx0, neg_zero]
          have := toFun_sub_le x (g - f) f
          simpa [hx0'] using this
        exact le_antisymm hle1 hle2
      have hq_mk : ∀ f : A, q_val (Ideal.Quotient.mk p f) = |x.toFun f| := fun _ => rfl
      have hq_zero : ∀ y : A ⧸ p, q_val y = 0 ↔ y = 0 := fun y => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [hq_mk, abs_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
        exact Iff.of_eq (congrArg (f ∈ ·) hp_eq).symm
      have hq_mul : ∀ y z : A ⧸ p, q_val (y * z) = q_val y * q_val z := fun y z => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
        change |x.toFun (f * g)| = |x.toFun f| * |x.toFun g|
        exact abs_toFun_mul x f g
      have hq_add : ∀ y z : A ⧸ p, q_val (y + z) ≤ max (q_val y) (q_val z) := fun y z => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
        change |x.toFun (f + g)| ≤ max |x.toFun f| |x.toFun g|
        exact toFun_sub_le x f g
      have hq_nn : ∀ y : A ⧸ p, 0 ≤ q_val y := fun y => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact abs_nonneg _
      have hrep : ∀ a : F, ∃ y : A ⧸ p, ∃ z : nonZeroDivisors (A ⧸ p), a = IsLocalization.mk' F y z := by
        intro a
        obtain ⟨⟨y, z⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (A ⧸ p)) a
        exact ⟨y, z, h.symm⟩
      let v : F → ℝ := fun a =>
        let r := Classical.choose (hrep a)
        let s := Classical.choose (Classical.choose_spec (hrep a))
        q_val r / q_val s.1
      have hv_mk' : ∀ (y : A ⧸ p) (z : nonZeroDivisors (A ⧸ p)),
          v (IsLocalization.mk' F y z) = q_val y / q_val z.1 := fun y z => by
        dsimp only [v]
        set r := Classical.choose (hrep (IsLocalization.mk' F y z))
        set s := Classical.choose (Classical.choose_spec (hrep (IsLocalization.mk' F y z)))
        have heq : IsLocalization.mk' F y z = IsLocalization.mk' F r s :=
          Classical.choose_spec (Classical.choose_spec (hrep (IsLocalization.mk' F y z)))
        have hmul : q_val (y * s.1) = q_val (r * z.1) := congrArg q_val (by
          apply IsFractionRing.injective (A ⧸ p) F
          rw [map_mul, map_mul]
          have h1 : IsLocalization.mk' F y z * algebraMap (A ⧸ p) F z.1 = algebraMap (A ⧸ p) F y :=
            IsLocalization.mk'_spec (M := nonZeroDivisors (A ⧸ p)) F y z
          have h2 : IsLocalization.mk' F r s * algebraMap (A ⧸ p) F s.1 = algebraMap (A ⧸ p) F r :=
            IsLocalization.mk'_spec (M := nonZeroDivisors (A ⧸ p)) F r s
          calc algebraMap (A ⧸ p) F y * algebraMap (A ⧸ p) F s.1
              = IsLocalization.mk' F y z * algebraMap (A ⧸ p) F z.1 * algebraMap (A ⧸ p) F s.1 := by rw [h1]
            _ = IsLocalization.mk' F r s * algebraMap (A ⧸ p) F s.1 * algebraMap (A ⧸ p) F z.1 := by rw [heq]; ring
            _ = algebraMap (A ⧸ p) F r * algebraMap (A ⧸ p) F z.1 := by rw [h2])
        rw [hq_mul, hq_mul] at hmul
        have hz0 : q_val z.1 ≠ 0 := mt (hq_zero z.1).mp (nonZeroDivisors.ne_zero z.2)
        have hs0 : q_val s.1 ≠ 0 := mt (hq_zero s.1).mp (nonZeroDivisors.ne_zero s.2)
        field_simp [hz0, hs0]; linarith
      refine ⟨v, fun f => ?_, fun a => ?_, fun a => ?_, fun a b => ?_, fun a b => ?_, fun a => ?_⟩
      · have : j f = IsLocalization.mk' F (Ideal.Quotient.mk p f) (1 : nonZeroDivisors (A ⧸ p)) := by
          simp [j, IsLocalization.mk'_one]
        rw [this, hv_mk', OneMemClass.coe_one, hq_mk]
        change |x.toFun f| / |x.toFun 1| = |x.toFun f|
        rw [abs_toFun_one, div_one]
      · obtain ⟨y, z, rfl⟩ := hrep a
        rw [hv_mk']; exact div_nonneg (hq_nn y) (hq_nn z.1)
      · obtain ⟨y, z, rfl⟩ := hrep a
        rw [hv_mk', div_eq_zero_iff]
        have hz0 : q_val z.1 ≠ 0 := mt (hq_zero z.1).mp (nonZeroDivisors.ne_zero z.2)
        simp only [hz0, or_false, hq_zero]
        constructor
        · intro hy; subst hy; simp
        · intro h0
          rw [IsLocalization.mk'_eq_zero_iff] at h0
          obtain ⟨t, ht⟩ := h0
          have := mul_eq_zero.mp ht
          exact this.resolve_left (nonZeroDivisors.ne_zero t.2)
      · obtain ⟨y1, z1, rfl⟩ := hrep a
        obtain ⟨y2, z2, rfl⟩ := hrep b
        rw [← IsLocalization.mk'_mul, hv_mk', hv_mk', hv_mk']
        change q_val (y1 * y2) / q_val (z1.1 * z2.1) = _
        rw [hq_mul, hq_mul]; ring
      · obtain ⟨y1, z1, rfl⟩ := hrep a
        obtain ⟨y2, z2, rfl⟩ := hrep b
        have hadd : IsLocalization.mk' F y1 z1 + IsLocalization.mk' F y2 z2 =
            IsLocalization.mk' F (y1 * z2.1 + y2 * z1.1) (z1 * z2) := by
          rw [IsLocalization.mk'_add]
        rw [hadd, hv_mk', hv_mk', hv_mk']
        change q_val (y1 * z2.1 + y2 * z1.1) / q_val (z1.1 * z2.1) ≤ _
        have hz1 : 0 < q_val z1.1 := lt_of_le_of_ne (hq_nn _) (Ne.symm (mt (hq_zero _).mp (nonZeroDivisors.ne_zero z1.2)))
        have hz2 : 0 < q_val z2.1 := lt_of_le_of_ne (hq_nn _) (Ne.symm (mt (hq_zero _).mp (nonZeroDivisors.ne_zero z2.2)))
        rw [hq_mul]
        calc q_val (y1 * z2.1 + y2 * z1.1) / (q_val z1.1 * q_val z2.1)
            ≤ max (q_val (y1 * z2.1)) (q_val (y2 * z1.1)) / (q_val z1.1 * q_val z2.1) :=
              div_le_div_of_nonneg_right (hq_add _ _) (mul_nonneg (le_of_lt hz1) (le_of_lt hz2))
          _ = max (q_val (y1 * z2.1) / (q_val z1.1 * q_val z2.1))
                  (q_val (y2 * z1.1) / (q_val z1.1 * q_val z2.1)) := by
              rw [max_div_div_right (mul_nonneg (le_of_lt hz1) (le_of_lt hz2))]
          _ = max (q_val y1 / q_val z1.1) (q_val y2 / q_val z2.1) := by
              rw [hq_mul, hq_mul]; congr 1 <;> field_simp [ne_of_gt hz1, ne_of_gt hz2]
      · obtain ⟨y, z, rfl⟩ := hrep a
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective z.1
        have hgp : g ∉ p := fun hm =>
          nonZeroDivisors.ne_zero z.2 (by rw [← hg, Ideal.Quotient.eq_zero_iff_mem.mpr hm])
        have hgj : (algebraMap (A ⧸ p) F) (Ideal.Quotient.mk p g) ≠ 0 := by
          rw [hg]; exact map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective (A ⧸ p) F) z.2
        refine ⟨f, g, hgp, ?_⟩
        change IsLocalization.mk' F (Ideal.Quotient.mk p f) z =
          (algebraMap (A ⧸ p) F) (Ideal.Quotient.mk p f) / (algebraMap (A ⧸ p) F) (Ideal.Quotient.mk p g)
        rw [IsLocalization.mk'_eq_iff_eq_mul, ← hg, div_mul_cancel₀ _ hgj]
    obtain ⟨v, hv_j, hv_nn, hv_zero, hv_mul, hv_add, hv_frac⟩ := habs_F
    let abv : AbsoluteValue F ℝ :=
      { toFun := v
        map_mul' := hv_mul
        nonneg' := hv_nn
        eq_zero' := hv_zero
        add_le' := fun a b => (hv_add a b).trans (max_le (le_add_of_nonneg_right (hv_nn b))
          (le_add_of_nonneg_left (hv_nn a))) }
    let instF : NormedField F :=
      { __ := (inferInstance : Field F)
        norm := abv
        dist := fun a b => abv (a - b)
        dist_self := fun a => by simp [abv]
        dist_comm := fun a b => by
          rw [show a - b = -(b - a) by ring, abv.map_neg]
        dist_triangle := fun a b c => by
          rw [show a - c = (a - b) + (b - c) by ring]
          exact abv.add_le _ _
        edist_dist := fun a b => by simp [ENNReal.ofReal_eq_coe_nnreal (abv.nonneg _)]
        eq_of_dist_eq_zero := fun h => sub_eq_zero.mp (abv.eq_zero.mp h)
        dist_eq := fun a b => by show abv (a - b) = abv (-a + b); rw [show a - b = -(-a + b) by ring, abv.map_neg]
        norm_mul := fun a b => abv.map_mul a b }
    let _ : NormedField F := instF
    let _ : UniformSpace F := instF.toUniformSpace
    let H := UniformSpace.Completion F
    let ι : A →+* H := (UniformSpace.Completion.coeRingHom : F →+* H).comp j
    have hcoe_div : ∀ a b : F, ((a / b : F) : H) = (a : H) / (b : H) := fun a b => by
      by_cases hb : b = 0
      · subst hb; simp only [div_zero, UniformSpace.Completion.coe_zero]
      · have hbn : (b : H) ≠ 0 := by
          intro h0; exact hb (UniformSpace.Completion.coe_injective F (by simpa using h0))
        rw [eq_div_iff hbn, ← UniformSpace.Completion.coe_mul, div_mul_cancel₀ a hb]
    refine ⟨⟨H, inferInstance, inferInstance, ι, fun f => ?_, ?_⟩⟩
    · change ‖((j f : F) : H)‖ = |x.toFun f|
      rw [UniformSpace.Completion.norm_coe]
      exact hv_j f
    · have hd1 : DenseRange ((↑) : F → H) := UniformSpace.Completion.denseRange_coe
      have hsurj : Set.range (fun p : A × A => ι p.1 / ι p.2) = Set.range ((↑) : F → H) := by
        ext h; constructor
        · rintro ⟨⟨f, g⟩, rfl⟩
          exact ⟨j f / j g, hcoe_div (j f) (j g)⟩
        · rintro ⟨a, rfl⟩
          obtain ⟨f, g, _, rfl⟩ := hv_frac a
          exact ⟨(f, g), (hcoe_div (j f) (j g)).symm⟩
      rw [DenseRange, hsurj]; exact hd1
  let d : ∀ x : RealAn K A vK, FiberData x := fun x => Classical.choice (hbuild x)
  exact ⟨{
    H := fun x => (d x).H
    inst := fun x => (d x).inst
    complete := fun x => (d x).complete
    ι := fun x => (d x).ι
    norm_ι := fun x => (d x).norm_ι
    dense := fun x => (d x).dense
  }⟩

private lemma continuous_eval (f : A) :
    Continuous (fun x : RealAn K A vK => x.toFun f) :=
  (continuous_apply f).comp continuous_induced_dom

private lemma continuous_abs_eval (f : A) :
    Continuous (fun x : RealAn K A vK => |x.toFun f|) :=
  (continuous_eval f).abs

private lemma isOpen_eval_ne_zero (f : A) :
    IsOpen {x : RealAn K A vK | x.toFun f ≠ 0} :=
  isOpen_ne.preimage (continuous_eval f)

private lemma isOpen_eval_pos (f : A) :
    IsOpen {x : RealAn K A vK | 0 < x.toFun f} :=
  isOpen_Ioi.preimage (continuous_eval f)

private lemma norm_sub_le_max_H (D : ValueFields K A vK) (x : RealAn K A vK) (a b : D.H x) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  have hfrac : ∀ (f1 g1 f2 g2 : A),
      ‖D.ι x f1 / D.ι x g1 - D.ι x f2 / D.ι x g2‖ ≤
        max ‖D.ι x f1 / D.ι x g1‖ ‖D.ι x f2 / D.ι x g2‖ := by
    intro f1 g1 f2 g2
    by_cases hg1 : D.ι x g1 = 0
    · simp [hg1]
    by_cases hg2 : D.ι x g2 = 0
    · simp [hg2]
    have h1 : D.ι x f1 / D.ι x g1 - D.ι x f2 / D.ι x g2 =
        D.ι x (f1 * g2 + -(f2 * g1)) / D.ι x (g1 * g2) := by
      rw [map_add, map_neg, map_mul, map_mul, map_mul]; field_simp [hg1, hg2]; ring
    rw [h1, norm_div, D.norm_ι, D.norm_ι, norm_div, norm_div, D.norm_ι, D.norm_ι, D.norm_ι, D.norm_ι]
    have hpos1 : 0 < |x.toFun g1| := by
      rw [← D.norm_ι]; exact norm_pos_iff.mpr hg1
    have hpos2 : 0 < |x.toFun g2| := by
      rw [← D.norm_ι]; exact norm_pos_iff.mpr hg2
    rw [abs_toFun_mul x g1 g2]
    calc |x.toFun (f1 * g2 + -(f2 * g1))| / (|x.toFun g1| * |x.toFun g2|)
        ≤ max |x.toFun (f1 * g2)| |x.toFun (-(f2 * g1))| / (|x.toFun g1| * |x.toFun g2|) :=
          div_le_div_of_nonneg_right (toFun_sub_le x _ _) (mul_nonneg (le_of_lt hpos1) (le_of_lt hpos2))
      _ = max (|x.toFun f1| * |x.toFun g2| / (|x.toFun g1| * |x.toFun g2|))
              (|x.toFun f2| * |x.toFun g1| / (|x.toFun g1| * |x.toFun g2|)) := by
          rw [max_div_div_right (mul_nonneg (le_of_lt hpos1) (le_of_lt hpos2)),
            toFun_neg, abs_neg, abs_toFun_mul, abs_toFun_mul]
      _ = max (|x.toFun f1| / |x.toFun g1|) (|x.toFun f2| / |x.toFun g2|) := by
          congr 1 <;> field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
  have hcl : IsClosed {p : D.H x × D.H x | ‖p.1 - p.2‖ ≤ max ‖p.1‖ ‖p.2‖} :=
    isClosed_le ((continuous_fst.sub continuous_snd).norm)
      ((continuous_fst.norm).max (continuous_snd.norm))
  have hd : DenseRange (fun pq : (A × A) × (A × A) =>
      (D.ι x pq.1.1 / D.ι x pq.1.2, D.ι x pq.2.1 / D.ι x pq.2.2)) :=
    (D.dense x).prodMap (D.dense x)
  have hall : ∀ p : D.H x × D.H x, ‖p.1 - p.2‖ ≤ max ‖p.1‖ ‖p.2‖ := fun p =>
    hd.induction_on p hcl fun pq => hfrac pq.1.1 pq.1.2 pq.2.1 pq.2.2
  exact hall (a, b)

private lemma norm_add_le_max_H (D : ValueFields K A vK) (x : RealAn K A vK) (a b : D.H x) :
    ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_neg_eq_add, norm_neg] using norm_sub_le_max_H D x a (-b)

private lemma norm_eq_of_norm_sub_lt (D : ValueFields K A vK) (x : RealAn K A vK)
    {a b : D.H x} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    simpa using norm_add_le_max_H D x (a - b) b
  have h2 : ‖b‖ ≤ max ‖a - b‖ ‖a‖ := by
    rw [max_comm]
    simpa [sub_eq_add_neg, add_comm, norm_sub_rev] using norm_sub_le_max_H D x a (a - b)
  rcases max_choice ‖a - b‖ ‖b‖ with hm | hm
  · linarith
  · rcases max_choice ‖a - b‖ ‖a‖ with hm' | hm' <;> linarith

private lemma pos_iff_of_near (D : ValueFields K A vK) (x : RealAn K A vK)
    {a b : D.H x} (h : ‖a - b‖ < ‖a‖) : Pos D x a ↔ Pos D x b := by
  have hba : ‖b‖ = ‖a‖ := norm_eq_of_norm_sub_lt D x h
  constructor
  · rintro ⟨f, g, hf, hg, hlt⟩
    refine ⟨f, g, hf, hg, ?_⟩
    calc ‖b - D.ι x f / D.ι x g‖ = ‖(b - a) + (a - D.ι x f / D.ι x g)‖ := by ring_nf
      _ ≤ max ‖b - a‖ ‖a - D.ι x f / D.ι x g‖ := norm_add_le_max_H D x _ _
      _ < ‖a‖ := max_lt (by rwa [norm_sub_rev]) hlt
      _ = ‖b‖ := hba.symm
  · rintro ⟨f, g, hf, hg, hlt⟩
    refine ⟨f, g, hf, hg, ?_⟩
    calc ‖a - D.ι x f / D.ι x g‖ = ‖(a - b) + (b - D.ι x f / D.ι x g)‖ := by ring_nf
      _ ≤ max ‖a - b‖ ‖b - D.ι x f / D.ι x g‖ := norm_add_le_max_H D x _ _
      _ < ‖a‖ := max_lt h (by rwa [← hba])

private lemma toFun_add_eq_max_of_pos (x : RealAn K A vK) {a b : A}
    (ha : 0 < x.toFun a) (hb : 0 < x.toFun b) :
    x.toFun (a + b) = max (x.toFun a) (x.toFun b) := by
  apply le_antisymm (x.add_le_max a b)
  apply max_le
  · have h := x.add_le_max (a + b) (-b)
    have heq : a + b + -b = a := by ring
    rw [heq, toFun_neg] at h
    rcases le_max_iff.mp h with h1 | h2
    · exact h1
    · linarith
  · have h := x.add_le_max (a + b) (-a)
    have heq : a + b + -a = b := by ring
    rw [heq, toFun_neg] at h
    rcases le_max_iff.mp h with h1 | h2
    · exact h1
    · linarith

private lemma abs_le_abs_sub_of_nonpos_pos (x : RealAn K A vK) {a b : A}
    (ha : x.toFun a ≤ 0) (hb : 0 < x.toFun b) :
    |x.toFun a| ≤ |x.toFun (a - b)| := by
  have h := x.min_le_add (a - b) b
  have heq : a - b + b = a := by ring
  rw [heq] at h
  have hsub : x.toFun (a - b) ≤ x.toFun a := by
    rcases min_cases (x.toFun (a - b)) (x.toFun b) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  rw [abs_of_nonpos ha, abs_of_nonpos (hsub.trans ha)]
  linarith

private lemma pos_frac_iff (D : ValueFields K A vK) (x : RealAn K A vK) (f g : A) (hg : x.toFun g ≠ 0) :
    Pos D x (D.ι x f / D.ι x g) ↔ 0 < x.toFun f * x.toFun g := by
  have hg' : D.ι x g ≠ 0 := by intro h0; apply hg; exact abs_eq_zero.mp (by rw [← D.norm_ι, h0, norm_zero])
  constructor
  · rintro ⟨f', g', hf', hg'', hlt⟩
    have hg''_ne : D.ι x g' ≠ 0 := by
      intro h0; have : |x.toFun g'| = 0 := by rw [← D.norm_ι, h0, norm_zero]
      rw [abs_eq_zero] at this; linarith
    let a : A := f * g * g' ^ 2
    let b : A := f' * g' * g ^ 2
    have hdiff : D.ι x f / D.ι x g - D.ι x f' / D.ι x g' = D.ι x (a - b) / D.ι x (g ^ 2 * g' ^ 2) := by
      dsimp only [a, b]
      simp only [map_sub, map_mul, map_pow]; field_simp [hg', hg''_ne]
    have hleft : D.ι x f / D.ι x g = D.ι x a / D.ι x (g ^ 2 * g' ^ 2) := by
      dsimp only [a]; simp only [map_mul, map_pow]; field_simp [hg', hg''_ne]
    rw [hdiff, hleft, norm_div, norm_div, D.norm_ι, D.norm_ι, D.norm_ι] at hlt
    have hden_pos : 0 < |x.toFun (g ^ 2 * g' ^ 2)| := by
      rw [x.map_mul, pow_two, x.map_mul, pow_two, x.map_mul]
      exact abs_pos.mpr (mul_ne_zero (mul_ne_zero hg hg) (mul_ne_zero (ne_of_gt hg'') (ne_of_gt hg'')))
    have hlt' : |x.toFun (a - b)| < |x.toFun a| := (div_lt_div_iff_of_pos_right hden_pos).mp hlt
    have hb_pos : 0 < x.toFun b := by
      dsimp only [b]; rw [x.map_mul, x.map_mul, pow_two, x.map_mul]
      have : 0 < x.toFun g * x.toFun g := mul_self_pos.mpr hg
      exact mul_pos (mul_pos hf' hg'') this
    have ha_pos : 0 < x.toFun a := by
      by_contra hle; push Not at hle
      linarith [abs_le_abs_sub_of_nonpos_pos x hle hb_pos]
    dsimp only [a] at ha_pos
    rw [x.map_mul, x.map_mul, pow_two, x.map_mul] at ha_pos
    have hg'_sq : 0 < x.toFun g' * x.toFun g' := mul_self_pos.mpr (ne_of_gt hg'')
    nlinarith
  · intro hpos
    by_cases hg_pos : 0 < x.toFun g
    · have hg_pos : 0 < x.toFun g := by assumption
      have hf_pos : 0 < x.toFun f := by nlinarith
      refine ⟨f, g, hf_pos, hg_pos, ?_⟩
      simp only [sub_self, norm_zero, norm_pos_iff]
      refine div_ne_zero ?_ hg'
      intro h0
      have : |x.toFun f| = 0 := by rw [← D.norm_ι, h0, norm_zero]
      rw [abs_eq_zero] at this; linarith
    · have hg_neg : x.toFun g < 0 := lt_of_le_of_ne (not_lt.mp (by assumption)) hg
      have hf_neg : x.toFun f < 0 := by nlinarith
      refine ⟨-f, -g, by rw [toFun_neg]; linarith, by rw [toFun_neg]; linarith, ?_⟩
      rw [map_neg, map_neg, neg_div_neg_eq, sub_self, norm_zero]
      refine norm_pos_iff.mpr (div_ne_zero ?_ hg')
      intro h0
      have : |x.toFun f| = 0 := by rw [← D.norm_ι, h0, norm_zero]
      rw [abs_eq_zero] at this; linarith

private lemma ι_ne_zero_iff (D : ValueFields K A vK) (x : RealAn K A vK) (g : A) :
    D.ι x g ≠ 0 ↔ x.toFun g ≠ 0 := by
  constructor
  · intro h0 hg; apply h0; exact norm_eq_zero.mp (by rw [D.norm_ι, hg, abs_zero])
  · intro hg h0; apply hg; exact abs_eq_zero.mp (by rw [← D.norm_ι, h0, norm_zero])

private lemma isAnalytic_const (D : ValueFields K A vK) (W : Set (RealAn K A vK)) (f : A) :
    IsAnalytic D W fun y => D.ι y.1 f := fun x =>
  ⟨Set.univ, isOpen_univ, trivial, fun ε hε =>
    ⟨f, 1, fun y _ => ⟨by rw [y.1.map_one]; norm_num, by simp [hε]⟩⟩⟩

private lemma isAnalytic_neg (D : ValueFields K A vK) (W : Set (RealAn K A vK))
    {s : ∀ y : W, D.H y.1} (hs : IsAnalytic D W s) :
    IsAnalytic D W fun y => -s y := fun x => by
  obtain ⟨V, hV, hxV, happrox⟩ := hs x
  refine ⟨V, hV, hxV, fun ε hε => ?_⟩
  obtain ⟨f, g, hfg⟩ := happrox ε hε
  refine ⟨-f, g, fun y hy => ?_⟩
  obtain ⟨hg, hlt⟩ := hfg y hy
  refine ⟨hg, ?_⟩
  rw [map_neg, neg_div, show -s y - -(D.ι y.1 f / D.ι y.1 g) = -(s y - D.ι y.1 f / D.ι y.1 g) by ring,
    norm_neg]
  exact hlt

private lemma isAnalytic_add (D : ValueFields K A vK) (W : Set (RealAn K A vK))
    {s t : ∀ y : W, D.H y.1} (hs : IsAnalytic D W s) (ht : IsAnalytic D W t) :
    IsAnalytic D W fun y => s y + t y := fun x => by
  obtain ⟨Vs, hVs, hxVs, happs⟩ := hs x
  obtain ⟨Vt, hVt, hxVt, happt⟩ := ht x
  refine ⟨Vs ∩ Vt, hVs.inter hVt, ⟨hxVs, hxVt⟩, fun ε hε => ?_⟩
  obtain ⟨f1, g1, h1⟩ := happs ε hε
  obtain ⟨f2, g2, h2⟩ := happt ε hε
  refine ⟨f1 * g2 + f2 * g1, g1 * g2, fun y ⟨hys, hyt⟩ => ?_⟩
  obtain ⟨hg1, hlt1⟩ := h1 y hys
  obtain ⟨hg2, hlt2⟩ := h2 y hyt
  have hg1' := (ι_ne_zero_iff D y.1 g1).mpr hg1
  have hg2' := (ι_ne_zero_iff D y.1 g2).mpr hg2
  refine ⟨by rw [y.1.map_mul]; exact mul_ne_zero hg1 hg2, ?_⟩
  have hfrac : D.ι y.1 (f1 * g2 + f2 * g1) / D.ι y.1 (g1 * g2) =
      D.ι y.1 f1 / D.ι y.1 g1 + D.ι y.1 f2 / D.ι y.1 g2 := by
    simp only [map_add, map_mul]; field_simp [hg1', hg2']
  rw [hfrac, show s y + t y - (D.ι y.1 f1 / D.ι y.1 g1 + D.ι y.1 f2 / D.ι y.1 g2) =
    (s y - D.ι y.1 f1 / D.ι y.1 g1) + (t y - D.ι y.1 f2 / D.ι y.1 g2) by ring]
  exact (norm_add_le_max_H D y.1 _ _).trans_lt (max_lt hlt1 hlt2)

private lemma isAnalytic_local_bound (D : ValueFields K A vK) (W : Set (RealAn K A vK))
    {s : ∀ y : W, D.H y.1} (hs : IsAnalytic D W s) (x : W) :
    ∃ (V : Set (RealAn K A vK)) (B : ℝ), IsOpen V ∧ x.1 ∈ V ∧ 0 < B ∧ ∀ y : W, y.1 ∈ V → ‖s y‖ ≤ B := by
  obtain ⟨V0, hV0, hxV0, happrox⟩ := hs x
  obtain ⟨f0, g0, hfg0⟩ := happrox 1 one_pos
  have hg0x : 0 < |x.1.toFun g0| := abs_pos.mpr (hfg0 x hxV0).1
  let c := |x.1.toFun g0| / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let M := |x.1.toFun f0| + 1
  let V := V0 ∩ {y : RealAn K A vK | c < |y.toFun g0|} ∩ {y : RealAn K A vK | |y.toFun f0| < M}
  have hV_open : IsOpen V :=
    (hV0.inter (isOpen_Ioi.preimage (continuous_abs_eval g0))).inter
      (isOpen_Iio.preimage (continuous_abs_eval f0))
  have hxV : x.1 ∈ V := ⟨⟨hxV0, by dsimp [c]; linarith⟩, by dsimp [M]; linarith⟩
  refine ⟨V, max (M / c) 1, hV_open, hxV, lt_max_of_lt_right one_pos, fun y ⟨⟨hy0, hyg⟩, hyf⟩ => ?_⟩
  have hlt := (hfg0 y hy0).2
  have hfrac_le : ‖D.ι y.1 f0 / D.ι y.1 g0‖ ≤ M / c := by
    rw [norm_div, D.norm_ι, D.norm_ι]
    calc |y.1.toFun f0| / |y.1.toFun g0| ≤ M / |y.1.toFun g0| :=
          div_le_div_of_nonneg_right (le_of_lt hyf) (le_of_lt (lt_trans hc_pos hyg))
      _ ≤ M / c := div_le_div_of_nonneg_left (by positivity) hc_pos (le_of_lt hyg)
  have hs_le : ‖s y‖ ≤ max ‖s y - D.ι y.1 f0 / D.ι y.1 g0‖ ‖D.ι y.1 f0 / D.ι y.1 g0‖ := by
    simpa using norm_add_le_max_H D y.1 (s y - D.ι y.1 f0 / D.ι y.1 g0) (D.ι y.1 f0 / D.ι y.1 g0)
  exact hs_le.trans (max_le (le_trans (le_of_lt hlt) (le_max_right _ _))
    (le_trans hfrac_le (le_max_left _ _)))

private lemma isAnalytic_mul (D : ValueFields K A vK) (W : Set (RealAn K A vK))
    {s t : ∀ y : W, D.H y.1} (hs : IsAnalytic D W s) (ht : IsAnalytic D W t) :
    IsAnalytic D W fun y => s y * t y := fun x => by
  obtain ⟨Bs_V, Bs, hBsV, hxBsV, hBs_pos, hBs⟩ := isAnalytic_local_bound D W hs x
  obtain ⟨Bt_V, Bt, hBtV, hxBtV, hBt_pos, hBt⟩ := isAnalytic_local_bound D W ht x
  obtain ⟨Vs, hVs, hxVs, happs⟩ := hs x
  obtain ⟨Vt, hVt, hxVt, happt⟩ := ht x
  refine ⟨(Bs_V ∩ Bt_V) ∩ (Vs ∩ Vt), (hBsV.inter hBtV).inter (hVs.inter hVt),
    ⟨⟨hxBsV, hxBtV⟩, ⟨hxVs, hxVt⟩⟩, fun ε hε => ?_⟩
  let B := max Bs Bt + 1
  have hB_pos : 0 < B := by positivity
  let δ := min 1 (ε / B)
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hB_pos)
  obtain ⟨f1, g1, h1⟩ := happs δ hδ_pos
  obtain ⟨f2, g2, h2⟩ := happt δ hδ_pos
  refine ⟨f1 * f2, g1 * g2, fun y ⟨⟨hyBs, hyBt⟩, ⟨hys, hyt⟩⟩ => ?_⟩
  obtain ⟨hg1, hlt1⟩ := h1 y hys
  obtain ⟨hg2, hlt2⟩ := h2 y hyt
  have hg1' := (ι_ne_zero_iff D y.1 g1).mpr hg1
  have hg2' := (ι_ne_zero_iff D y.1 g2).mpr hg2
  refine ⟨by rw [y.1.map_mul]; exact mul_ne_zero hg1 hg2, ?_⟩
  have hfrac : D.ι y.1 (f1 * f2) / D.ι y.1 (g1 * g2) =
      (D.ι y.1 f1 / D.ι y.1 g1) * (D.ι y.1 f2 / D.ι y.1 g2) := by
    simp only [map_mul]; field_simp [hg1', hg2']
  rw [hfrac, show s y * t y - (D.ι y.1 f1 / D.ι y.1 g1) * (D.ι y.1 f2 / D.ι y.1 g2) =
    (s y - D.ι y.1 f1 / D.ι y.1 g1) * t y +
      (D.ι y.1 f1 / D.ι y.1 g1) * (t y - D.ι y.1 f2 / D.ι y.1 g2) by ring]
  have hf1_le : ‖D.ι y.1 f1 / D.ι y.1 g1‖ ≤ B := by
    have hle : ‖D.ι y.1 f1 / D.ι y.1 g1‖ ≤ max ‖s y - D.ι y.1 f1 / D.ι y.1 g1‖ ‖s y‖ := by
      rw [max_comm]
      simpa [sub_eq_add_neg, add_comm, norm_sub_rev] using
        norm_sub_le_max_H D y.1 (s y) (s y - D.ι y.1 f1 / D.ι y.1 g1)
    exact hle.trans (max_le (by linarith [min_le_left 1 (ε / B), le_max_left Bs Bt])
      (by linarith [hBs y hyBs, le_max_left Bs Bt]))
  have hδB : δ * B ≤ ε := (le_div_iff₀ hB_pos).mp (min_le_right 1 (ε / B))
  have ht_le : ‖t y‖ ≤ B := by linarith [hBt y hyBt, le_max_right Bs Bt]
  have hterm1 : ‖(s y - D.ι y.1 f1 / D.ι y.1 g1) * t y‖ < ε := by
    rw [norm_mul]
    calc ‖s y - D.ι y.1 f1 / D.ι y.1 g1‖ * ‖t y‖
        ≤ ‖s y - D.ι y.1 f1 / D.ι y.1 g1‖ * B :=
          mul_le_mul_of_nonneg_left ht_le (norm_nonneg _)
      _ < δ * B := mul_lt_mul_of_pos_right hlt1 hB_pos
      _ ≤ ε := hδB
  have hterm2 : ‖(D.ι y.1 f1 / D.ι y.1 g1) * (t y - D.ι y.1 f2 / D.ι y.1 g2)‖ < ε := by
    rw [norm_mul]
    calc ‖D.ι y.1 f1 / D.ι y.1 g1‖ * ‖t y - D.ι y.1 f2 / D.ι y.1 g2‖
        ≤ B * ‖t y - D.ι y.1 f2 / D.ι y.1 g2‖ :=
          mul_le_mul_of_nonneg_right hf1_le (norm_nonneg _)
      _ < B * δ := mul_lt_mul_of_pos_left hlt2 hB_pos
      _ = δ * B := mul_comm _ _
      _ ≤ ε := hδB
  exact (norm_add_le_max_H D y.1 _ _).trans_lt (max_lt hterm1 hterm2)

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_363709.main := by
  intro K A _ _ _ vK
  refine ⟨exists_valueFields K A vK, fun D => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- (1) Analytic functions form a subring containing image of A
    intro W
    refine ⟨⟨{
      carrier := {s | IsAnalytic D W s}
      zero_mem' := by change IsAnalytic D W fun _ => 0; simpa only [map_zero] using isAnalytic_const D W 0
      one_mem' := by change IsAnalytic D W fun _ => 1; simpa only [map_one] using isAnalytic_const D W 1
      neg_mem' := fun hs => isAnalytic_neg D W hs
      add_mem' := fun hs ht => isAnalytic_add D W hs ht
      mul_mem' := fun hs ht => isAnalytic_mul D W hs ht
    }, fun _ => Iff.rfl⟩, isAnalytic_const D W⟩
  · -- (2) Restriction
    intro W W' hW s hs x
    obtain ⟨V, hV, hxV, happrox⟩ := hs ⟨x.1, hW x.2⟩
    exact ⟨V, hV, hxV, fun ε hε => by
      obtain ⟨f, g, hfg⟩ := happrox ε hε
      exact ⟨f, g, fun y hy => hfg ⟨y.1, hW y.2⟩ hy⟩⟩
  · -- (3) Unique gluing
    intro W J V hV hcov s hs hcompat
    have hidx : ∀ y : W, ∃ j : J, y.1 ∈ V j := fun y => Set.mem_iUnion.mp (hcov y.2)
    let t : ∀ y : W, D.H y.1 := fun y => s (Classical.choose (hidx y)) ⟨y.1, y.2, Classical.choose_spec (hidx y)⟩
    have htagree : ∀ j y (h : y ∈ W ∩ V j), t ⟨y, h.1⟩ = s j ⟨y, h⟩ := fun j y h =>
      hcompat _ j y ⟨h.1, Classical.choose_spec (hidx ⟨y, h.1⟩)⟩ h
    refine ⟨t, ⟨?_, htagree⟩, fun t' ⟨_, ht'⟩ => ?_⟩
    · intro x
      obtain ⟨j, hj⟩ := hidx x
      obtain ⟨U, hU, hxU, happrox⟩ := hs j ⟨x.1, x.2, hj⟩
      refine ⟨V j ∩ U, (hV j).inter hU, ⟨hj, hxU⟩, fun ε hε => ?_⟩
      obtain ⟨f, g, hfg⟩ := happrox ε hε
      refine ⟨f, g, fun y ⟨hyj, hyU⟩ => ?_⟩
      rw [htagree j y.1 ⟨y.2, hyj⟩]
      exact hfg ⟨y.1, y.2, hyj⟩ hyU
    · funext y
      obtain ⟨j, hj⟩ := hidx y
      rw [ht' j y.1 ⟨y.2, hj⟩, htagree j y.1 ⟨y.2, hj⟩]
  · -- (4) Local invertibility of nonvanishing analytic functions
    intro W s hs x hx_ne
    let c : ℝ := ‖s x‖
    have hc_pos : 0 < c := norm_pos_iff.mpr hx_ne
    obtain ⟨V0, hV0, hxV0, happrox0⟩ := hs x
    obtain ⟨f0, g0, hfg0⟩ := happrox0 (c / 2) (by linarith)
    have hnorm_fg0 : ‖D.ι x.1 f0 / D.ι x.1 g0‖ = c :=
      norm_eq_of_norm_sub_lt D x.1 (by linarith [(hfg0 x hxV0).2])
    have hx_ineq : c / 2 * |x.1.toFun g0| < |x.1.toFun f0| := by
      have hg0_pos : 0 < |x.1.toFun g0| := abs_pos.mpr (hfg0 x hxV0).1
      rw [norm_div, D.norm_ι, D.norm_ι] at hnorm_fg0
      have hdiv : |x.1.toFun f0| = c * |x.1.toFun g0| := (div_eq_iff (ne_of_gt hg0_pos)).mp hnorm_fg0
      nlinarith
    let V := V0 ∩ {y : RealAn K A vK | c / 2 * |y.toFun g0| < |y.toFun f0|}
    have hV_open : IsOpen V :=
      hV0.inter (isOpen_lt (continuous_const.mul (continuous_abs_eval g0)) (continuous_abs_eval f0))
    have hnorm_gt : ∀ y : W, y.1 ∈ V → c / 2 < ‖s y‖ := fun y ⟨hy0, hyi⟩ => by
      have hg0_pos : 0 < |y.1.toFun g0| := abs_pos.mpr (hfg0 y hy0).1
      have hf0_gt : c / 2 < ‖D.ι y.1 f0 / D.ι y.1 g0‖ := by
        rw [norm_div, D.norm_ι, D.norm_ι]
        exact (lt_div_iff₀ hg0_pos).mpr hyi
      have hsub := (hfg0 y hy0).2
      have heq : ‖D.ι y.1 f0 / D.ι y.1 g0‖ = ‖s y‖ := by
        symm; exact norm_eq_of_norm_sub_lt D y.1 (by rw [norm_sub_rev]; linarith)
      linarith
    let t : ∀ y : (W ∩ V : Set (RealAn K A vK)), D.H y.1 := fun y => (s ⟨y.1, y.2.1⟩)⁻¹
    refine ⟨V, hV_open, ⟨hxV0, hx_ineq⟩, t, ?_, fun y hy => ?_⟩
    · intro x'
      obtain ⟨U, hU, hx'U, happrox⟩ := hs ⟨x'.1, x'.2.1⟩
      refine ⟨V ∩ U, hV_open.inter hU, ⟨x'.2.2, hx'U⟩, fun ε hε => ?_⟩
      let δ := min (c / 2) (ε * (c / 2) ^ 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
      obtain ⟨f, g, hfg⟩ := happrox δ hδ_pos
      refine ⟨g, f, fun y ⟨hyV, hyU⟩ => ?_⟩
      obtain ⟨hg, hlt⟩ := hfg ⟨y.1, y.2.1⟩ hyU
      have hs_gt : c / 2 < ‖s ⟨y.1, y.2.1⟩‖ := hnorm_gt ⟨y.1, y.2.1⟩ hyV
      have hlt_c2 : ‖s ⟨y.1, y.2.1⟩ - D.ι y.1 f / D.ι y.1 g‖ < ‖s ⟨y.1, y.2.1⟩‖ := by
        linarith [min_le_left (c / 2) (ε * (c / 2) ^ 2)]
      have hfg_norm : ‖D.ι y.1 f / D.ι y.1 g‖ = ‖s ⟨y.1, y.2.1⟩‖ :=
        norm_eq_of_norm_sub_lt D y.1 hlt_c2
      have hfg_gt : c / 2 < ‖D.ι y.1 f / D.ι y.1 g‖ := by linarith
      have hg' := (ι_ne_zero_iff D y.1 g).mpr hg
      have hf' : D.ι y.1 f ≠ 0 := by
        intro h0; rw [h0, zero_div, norm_zero] at hfg_gt; linarith
      refine ⟨(ι_ne_zero_iff D y.1 f).mp hf', ?_⟩
      have hs_ne : s ⟨y.1, y.2.1⟩ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hinv_diff : (s ⟨y.1, y.2.1⟩)⁻¹ - D.ι y.1 g / D.ι y.1 f =
          (D.ι y.1 f / D.ι y.1 g - s ⟨y.1, y.2.1⟩) / (s ⟨y.1, y.2.1⟩ * (D.ι y.1 f / D.ι y.1 g)) := by
        field_simp [hs_ne, hf', hg']
      change ‖(s ⟨y.1, y.2.1⟩)⁻¹ - D.ι y.1 g / D.ι y.1 f‖ < ε
      rw [hinv_diff, norm_div, norm_sub_rev, norm_mul]
      have hden_ge : (c / 2) ^ 2 < ‖s ⟨y.1, y.2.1⟩‖ * ‖D.ι y.1 f / D.ι y.1 g‖ := by nlinarith
      have hlt_eps : ‖s ⟨y.1, y.2.1⟩ - D.ι y.1 f / D.ι y.1 g‖ < ε * (c / 2) ^ 2 :=
        lt_of_lt_of_le hlt (min_le_right _ _)
      calc ‖s ⟨y.1, y.2.1⟩ - D.ι y.1 f / D.ι y.1 g‖ / (‖s ⟨y.1, y.2.1⟩‖ * ‖D.ι y.1 f / D.ι y.1 g‖)
          < (ε * (c / 2) ^ 2) / ((c / 2) ^ 2) := by
            have h1 : 0 < (c / 2) ^ 2 := by positivity
            have h2 : 0 < ‖s ⟨y.1, y.2.1⟩‖ * ‖D.ι y.1 f / D.ι y.1 g‖ := lt_trans h1 hden_ge
            refine (div_lt_div_iff₀ h2 h1).mpr ?_
            calc ‖s ⟨y.1, y.2.1⟩ - D.ι y.1 f / D.ι y.1 g‖ * (c / 2) ^ 2
                < (ε * (c / 2) ^ 2) * (c / 2) ^ 2 := mul_lt_mul_of_pos_right hlt_eps h1
              _ ≤ (ε * (c / 2) ^ 2) * (‖s ⟨y.1, y.2.1⟩‖ * ‖D.ι y.1 f / D.ι y.1 g‖) :=
                  mul_le_mul_of_nonneg_left (le_of_lt hden_ge) (by positivity)
        _ = ε := by field_simp [show c / 2 ≠ 0 by linarith]
    · exact mul_inv_cancel₀ (norm_pos_iff.mp (lt_trans (by linarith) (hnorm_gt ⟨y, hy.1⟩ hy.2)))
  · -- (5) Pos is the positive cone of a field ordering inducing x
    intro x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h hh
      have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      obtain ⟨⟨f, g⟩, hfg⟩ := Metric.denseRange_iff.mp (D.dense x) h ‖h‖ hh_pos
      rw [dist_eq_norm] at hfg
      dsimp only at hfg
      have hfg' : ‖D.ι x f / D.ι x g - h‖ < ‖h‖ := by rwa [norm_sub_rev] at hfg
      have hfg_norm : ‖D.ι x f / D.ι x g‖ = ‖h‖ := norm_eq_of_norm_sub_lt D x hfg
      have hg' : D.ι x g ≠ 0 := by intro h0; rw [h0, div_zero, norm_zero] at hfg_norm; linarith
      have hf' : D.ι x f ≠ 0 := by intro h0; rw [h0, zero_div, norm_zero] at hfg_norm; linarith
      have hg : x.toFun g ≠ 0 := (ι_ne_zero_iff D x g).mp hg'
      have hf : x.toFun f ≠ 0 := (ι_ne_zero_iff D x f).mp hf'
      rcases lt_or_gt_of_ne (mul_ne_zero hf hg) with hneg | hpos
      · right
        have hnear : ‖-h - D.ι x (-f) / D.ι x g‖ < ‖-h‖ := by
          rw [map_neg, neg_div, show -h - -(D.ι x f / D.ι x g) = -(h - D.ι x f / D.ι x g) by ring,
            norm_neg, norm_neg]
          exact hfg
        exact (pos_iff_of_near D x hnear).mpr
          ((pos_frac_iff D x (-f) g hg).mpr (by rw [toFun_neg]; linarith))
      · left
        exact (pos_iff_of_near D x hfg).mpr
          ((pos_frac_iff D x f g hg).mpr hpos)
    · rintro h ⟨⟨f1, g1, hf1, hg1, hlt1⟩, ⟨f2, g2, hf2, hg2, hlt2⟩⟩
      have hdiff : ‖D.ι x f1 / D.ι x g1 - D.ι x (-f2) / D.ι x g2‖ < ‖D.ι x f1 / D.ι x g1‖ := by
        have heq1 : ‖D.ι x f1 / D.ι x g1‖ = ‖h‖ := norm_eq_of_norm_sub_lt D x hlt1
        rw [map_neg, neg_div, show D.ι x f1 / D.ι x g1 - -(D.ι x f2 / D.ι x g2) =
          (D.ι x f1 / D.ι x g1 - h) - (-h - D.ι x f2 / D.ι x g2) by ring]
        calc ‖(D.ι x f1 / D.ι x g1 - h) - (-h - D.ι x f2 / D.ι x g2)‖
            ≤ max ‖D.ι x f1 / D.ι x g1 - h‖ ‖-h - D.ι x f2 / D.ι x g2‖ := norm_sub_le_max_H D x _ _
          _ < ‖h‖ := max_lt (by rwa [norm_sub_rev]) (by rwa [norm_neg] at hlt2)
          _ = ‖D.ι x f1 / D.ι x g1‖ := heq1.symm
      have hp1 : Pos D x (D.ι x f1 / D.ι x g1) :=
        (pos_frac_iff D x f1 g1 (ne_of_gt hg1)).mpr (mul_pos hf1 hg1)
      have hp2 : Pos D x (D.ι x (-f2) / D.ι x g2) :=
        (pos_iff_of_near D x hdiff).mp hp1
      have hneg := (pos_frac_iff D x (-f2) g2 (ne_of_gt hg2)).mp hp2
      rw [toFun_neg] at hneg
      nlinarith
    · rintro a b ⟨f1, g1, hf1, hg1, hlt1⟩ ⟨f2, g2, hf2, hg2, hlt2⟩
      have hg1' := (ι_ne_zero_iff D x g1).mpr (ne_of_gt hg1)
      have hg2' := (ι_ne_zero_iff D x g2).mpr (ne_of_gt hg2)
      have ha_eq : ‖D.ι x f1 / D.ι x g1‖ = ‖a‖ := norm_eq_of_norm_sub_lt D x hlt1
      have hb_eq : ‖D.ι x f2 / D.ι x g2‖ = ‖b‖ := norm_eq_of_norm_sub_lt D x hlt2
      constructor
      · have hsum_frac : D.ι x (f1 * g2 + f2 * g1) / D.ι x (g1 * g2) =
            D.ι x f1 / D.ι x g1 + D.ι x f2 / D.ι x g2 := by
          simp only [map_add, map_mul]; field_simp [hg1', hg2']
        have hsum_norm : ‖D.ι x (f1 * g2 + f2 * g1) / D.ι x (g1 * g2)‖ = max ‖a‖ ‖b‖ := by
          have hg12_pos : 0 < x.toFun (g1 * g2) := by rw [x.map_mul]; exact mul_pos hg1 hg2
          have hu_pos : 0 < x.toFun (f1 * g2) := by rw [x.map_mul]; exact mul_pos hf1 hg2
          have hv_pos : 0 < x.toFun (f2 * g1) := by rw [x.map_mul]; exact mul_pos hf2 hg1
          have hnum : |x.toFun (f1 * g2 + f2 * g1)| = max |x.toFun (f1 * g2)| |x.toFun (f2 * g1)| := by
            rw [toFun_add_eq_max_of_pos x hu_pos hv_pos,
              abs_of_pos (lt_max_of_lt_left hu_pos), abs_of_pos hu_pos, abs_of_pos hv_pos]
          rw [norm_div, D.norm_ι, D.norm_ι, hnum, abs_toFun_mul, abs_toFun_mul, abs_toFun_mul,
            ← max_div_div_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
          rw [← ha_eq, ← hb_eq, norm_div, norm_div, D.norm_ι, D.norm_ι, D.norm_ι, D.norm_ι]
          congr 1 <;> field_simp [ne_of_gt (abs_pos.mpr (ne_of_gt hg1)), ne_of_gt (abs_pos.mpr (ne_of_gt hg2))]
        have hnear : ‖D.ι x (f1 * g2 + f2 * g1) / D.ι x (g1 * g2) - (a + b)‖ <
            ‖D.ι x (f1 * g2 + f2 * g1) / D.ι x (g1 * g2)‖ := by
          rw [hsum_norm, hsum_frac, show D.ι x f1 / D.ι x g1 + D.ι x f2 / D.ι x g2 - (a + b) =
            (D.ι x f1 / D.ι x g1 - a) + (D.ι x f2 / D.ι x g2 - b) by ring]
          calc ‖(D.ι x f1 / D.ι x g1 - a) + (D.ι x f2 / D.ι x g2 - b)‖
              ≤ max ‖D.ι x f1 / D.ι x g1 - a‖ ‖D.ι x f2 / D.ι x g2 - b‖ := norm_add_le_max_H D x _ _
            _ < max ‖a‖ ‖b‖ := max_lt (by rw [norm_sub_rev]; exact lt_of_lt_of_le hlt1 (le_max_left _ _))
                                      (by rw [norm_sub_rev]; exact lt_of_lt_of_le hlt2 (le_max_right _ _))
        have hpf : Pos D x (D.ι x (f1 * g2 + f2 * g1) / D.ι x (g1 * g2)) := by
          refine (pos_frac_iff D x (f1 * g2 + f2 * g1) (g1 * g2)
            (by rw [x.map_mul]; exact ne_of_gt (mul_pos hg1 hg2))).mpr ?_
          have hu : 0 < x.toFun (f1 * g2) := by rw [x.map_mul]; exact mul_pos hf1 hg2
          have hv : 0 < x.toFun (f2 * g1) := by rw [x.map_mul]; exact mul_pos hf2 hg1
          rw [toFun_add_eq_max_of_pos x hu hv, x.map_mul g1 g2]
          exact mul_pos (lt_max_of_lt_left hu) (mul_pos hg1 hg2)
        exact (pos_iff_of_near D x hnear).mp hpf
      · refine ⟨f1 * f2, g1 * g2, by rw [x.map_mul]; exact mul_pos hf1 hf2,
          by rw [x.map_mul]; exact mul_pos hg1 hg2, ?_⟩
        have hprod_frac : D.ι x (f1 * f2) / D.ι x (g1 * g2) =
            (D.ι x f1 / D.ι x g1) * (D.ι x f2 / D.ι x g2) := by
          simp only [map_mul]; field_simp [hg1', hg2']
        rw [hprod_frac, show a * b - (D.ι x f1 / D.ι x g1) * (D.ι x f2 / D.ι x g2) =
          (a - D.ι x f1 / D.ι x g1) * b + (D.ι x f1 / D.ι x g1) * (b - D.ι x f2 / D.ι x g2) by ring,
          norm_mul]
        have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg _) hlt1
        have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt (norm_nonneg _) hlt2
        exact (norm_add_le_max_H D x _ _).trans_lt (max_lt
          (by rw [norm_mul]; exact mul_lt_mul_of_pos_right hlt1 hb_pos)
          (by rw [norm_mul, ha_eq]; exact mul_lt_mul_of_pos_left hlt2 ha_pos))
    · intro f
      have h := pos_frac_iff D x f 1 (by rw [x.map_one]; norm_num)
      simpa [x.map_one] using h
  · -- (6) Positivity locus is open
    intro W s hs
    have hlocal : ∀ x : W, Pos D x.1 (s x) →
        ∃ U : Set (RealAn K A vK), IsOpen U ∧ x.1 ∈ U ∧ ∀ y : W, y.1 ∈ U → Pos D y.1 (s y) := by
      intro x hx_pos
      have hs_pos : 0 < ‖s x‖ := by
        obtain ⟨_, _, _, _, hlt⟩ := hx_pos
        exact lt_of_le_of_lt (norm_nonneg _) hlt
      let c := ‖s x‖
      obtain ⟨V0, hV0, hxV0, happrox⟩ := hs x
      obtain ⟨f0, g0, hfg0⟩ := happrox (c / 2) (by linarith)
      have hfg0_pos : Pos D x.1 (D.ι x.1 f0 / D.ι x.1 g0) :=
        (pos_iff_of_near D x.1 (by linarith [(hfg0 x hxV0).2])).mp hx_pos
      have hsign : 0 < x.1.toFun f0 * x.1.toFun g0 :=
        (pos_frac_iff D x.1 f0 g0 (hfg0 x hxV0).1).mp hfg0_pos
      have hnorm_fg0 : ‖D.ι x.1 f0 / D.ι x.1 g0‖ = c :=
        norm_eq_of_norm_sub_lt D x.1 (by linarith [(hfg0 x hxV0).2])
      have hx_ineq : c / 2 * |x.1.toFun g0| < |x.1.toFun f0| := by
        have hg0p : 0 < |x.1.toFun g0| := abs_pos.mpr (hfg0 x hxV0).1
        rw [norm_div, D.norm_ι, D.norm_ι] at hnorm_fg0
        have := (div_eq_iff (ne_of_gt hg0p)).mp hnorm_fg0
        nlinarith
      let U := V0 ∩ {y : RealAn K A vK | 0 < y.toFun f0 * y.toFun g0} ∩
        {y : RealAn K A vK | c / 2 * |y.toFun g0| < |y.toFun f0|}
      have hU_open : IsOpen U :=
        (hV0.inter (isOpen_Ioi.preimage ((continuous_eval f0).mul (continuous_eval g0)))).inter
          (isOpen_lt (continuous_const.mul (continuous_abs_eval g0)) (continuous_abs_eval f0))
      refine ⟨U, hU_open, ⟨⟨hxV0, hsign⟩, hx_ineq⟩, fun y ⟨⟨hy0, hys⟩, hyi⟩ => ?_⟩
      have hpy : Pos D y.1 (D.ι y.1 f0 / D.ι y.1 g0) :=
        (pos_frac_iff D y.1 f0 g0 (hfg0 y hy0).1).mpr hys
      have hnear : ‖D.ι y.1 f0 / D.ι y.1 g0 - s y‖ < ‖D.ι y.1 f0 / D.ι y.1 g0‖ := by
        have hg0p : 0 < |y.1.toFun g0| := abs_pos.mpr (hfg0 y hy0).1
        have hgt : c / 2 < ‖D.ι y.1 f0 / D.ι y.1 g0‖ := by
          rw [norm_div, D.norm_ι, D.norm_ι]; exact (lt_div_iff₀ hg0p).mpr hyi
        rw [norm_sub_rev]; linarith [(hfg0 y hy0).2]
      exact (pos_iff_of_near D y.1 hnear).mp hpy
    let V : Set (RealAn K A vK) :=
      ⋃ (x : {x : W // Pos D x.1 (s x)}), Classical.choose (hlocal x.1 x.2)
    refine ⟨V, isOpen_iUnion fun x => (Classical.choose_spec (hlocal x.1 x.2)).1, fun y => ?_⟩
    constructor
    · intro hy
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, (Classical.choose_spec (hlocal y hy)).2.1⟩
    · intro hy
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
      exact (Classical.choose_spec (hlocal x.1 x.2)).2.2 y hx

