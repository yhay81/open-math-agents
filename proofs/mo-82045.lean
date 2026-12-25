import OMAStatements.S_mo_82045
import Mathlib

open OMA.S_mo_82045

namespace OMA.P_mo_82045

private noncomputable def psUnitEquiv (K : Type*) [Field K] :
    (PowerSeries K)ˣ ≃* Kˣ × ↥(onePlusTSubgroup K) :=
  let c0 : (PowerSeries K)ˣ →* Kˣ := Units.map PowerSeries.constantCoeff.toMonoidHom
  let fwd : (PowerSeries K)ˣ →* Kˣ × ↥(onePlusTSubgroup K) :=
    { toFun := fun u =>
        (c0 u, ⟨(Units.map (PowerSeries.C (R := K)).toMonoidHom (c0 u)⁻¹) * u, by
          show PowerSeries.constantCoeff
            (((Units.map (PowerSeries.C (R := K)).toMonoidHom (c0 u)⁻¹ * u : (PowerSeries K)ˣ) : PowerSeries K)) = 1
          rw [Units.val_mul, map_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
              MonoidHom.coe_coe, PowerSeries.constantCoeff_C]
          exact Units.inv_mul (c0 u)⟩)
      map_one' := by
        apply Prod.ext
        · exact map_one c0
        · apply Subtype.ext; simp [c0]
      map_mul' := fun a b => by
        apply Prod.ext
        · exact map_mul c0 a b
        · apply Subtype.ext
          change (Units.map (PowerSeries.C (R := K)).toMonoidHom (c0 (a * b))⁻¹) * (a * b) =
            (Units.map (PowerSeries.C (R := K)).toMonoidHom (c0 a)⁻¹ * a) *
            (Units.map (PowerSeries.C (R := K)).toMonoidHom (c0 b)⁻¹ * b)
          rw [map_mul, mul_inv_rev, map_mul]
          simp only [mul_comm, mul_left_comm, mul_assoc] }
  MulEquiv.ofBijective fwd (by
    constructor
    · intro a b h
      have h1 : c0 a = c0 b := congrArg Prod.fst h
      have h2 : (Units.map (PowerSeries.C (R := K)).toMonoidHom (c0 a)⁻¹) * a =
          (Units.map (PowerSeries.C (R := K)).toMonoidHom (c0 b)⁻¹) * b :=
        congrArg (fun p => p.2.1) h
      rw [h1] at h2
      exact mul_left_cancel h2
    · rintro ⟨c, ⟨v, hv⟩⟩
      let u : (PowerSeries K)ˣ := Units.map (PowerSeries.C (R := K)).toMonoidHom c * v
      have hc0 : c0 u = c := by
        apply Units.ext
        change PowerSeries.constantCoeff (PowerSeries.C (R := K) (c : K) * (v : PowerSeries K)) = (c : K)
        rw [map_mul, PowerSeries.constantCoeff_C, hv, mul_one]
      refine ⟨u, ?_⟩
      apply Prod.ext
      · exact hc0
      · apply Subtype.ext
        change Units.map (PowerSeries.C (R := K)).toMonoidHom (c0 u)⁻¹ * u = v
        rw [hc0]; dsimp only [u]; rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul])

private noncomputable def onePlusTEquivSeq (K : Type*) [Field K] :
    ↥(onePlusTSubgroup K) ≃ (ℕ → K) :=
  let fwd : ↥(onePlusTSubgroup K) → (ℕ → K) :=
    fun u n => PowerSeries.coeff (n + 1) (u.1 : PowerSeries K)
  let mkPS : (ℕ → K) → PowerSeries K :=
    fun s => PowerSeries.mk (fun n => match n with | 0 => 1 | m + 1 => s m)
  let mkUnit : (ℕ → K) → ↥(onePlusTSubgroup K) :=
    fun s =>
      have hc0 : PowerSeries.constantCoeff (mkPS s) = 1 := by
        simp [mkPS]
      have hunit : IsUnit (mkPS s) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, hc0]
        exact isUnit_one
      ⟨hunit.unit, by
        change PowerSeries.constantCoeff (mkPS s) = 1
        exact hc0⟩
  { toFun := fwd
    invFun := mkUnit
    left_inv := fun ⟨u, hu⟩ => by
      apply Subtype.ext; apply Units.ext; apply PowerSeries.ext
      intro n
      cases n with
      | zero =>
        change PowerSeries.coeff 0 (mkPS (fwd ⟨u, hu⟩)) = PowerSeries.coeff 0 (u : PowerSeries K)
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hu]
        simp [mkPS]
      | succ m =>
        change PowerSeries.coeff (m + 1) (mkPS (fwd ⟨u, hu⟩)) = PowerSeries.coeff (m + 1) (u : PowerSeries K)
        simp [mkPS, fwd]
    right_inv := fun s => by
      funext n
      change PowerSeries.coeff (n + 1) (mkPS s) = s n
      simp [mkPS] }

private theorem laurentUnitEquiv_spec (K : Type*) [Field K] :
    ∃ e : (LaurentSeries K)ˣ ≃* Multiplicative ℤ × (PowerSeries K)ˣ,
      (∀ f : (LaurentSeries K)ˣ, (e f).1.toAdd = f.1.order) ∧
      (∀ u : (PowerSeries K)ˣ,
        e.symm (1, u) = Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom u) := by
  let tUnit : (LaurentSeries K)ˣ :=
    { val := HahnSeries.single (1 : ℤ) (1 : K)
      inv := HahnSeries.single (-1 : ℤ) (1 : K)
      val_inv := by rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel, HahnSeries.single_zero_one]
      inv_val := by rw [HahnSeries.single_mul_single, one_mul, neg_add_cancel, HahnSeries.single_zero_one] }
  have ht_val : (tUnit : LaurentSeries K) = HahnSeries.single (1 : ℤ) (1 : K) := rfl
  have ht_pow : ∀ n : ℤ, ((tUnit ^ n : (LaurentSeries K)ˣ) : LaurentSeries K) =
      HahnSeries.single n (1 : K) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [HahnSeries.single_zero_one]
    | succ k ih =>
      rw [zpow_add_one, Units.val_mul, ih, ht_val, HahnSeries.single_mul_single, one_mul]
    | pred k ih =>
      rw [zpow_sub_one, Units.val_mul, ih]
      change HahnSeries.single (-k : ℤ) (1 : K) * HahnSeries.single (-1 : ℤ) (1 : K) = _
      rw [HahnSeries.single_mul_single, one_mul]
      congr 1
  have hofPS_neg : ∀ (p : PowerSeries K) {k : ℤ}, k < 0 →
      (HahnSeries.ofPowerSeries ℤ K p).coeff k = 0 := by
    intro p k hk
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
    rintro ⟨n, _, rfl⟩
    change (n : ℤ) < 0 at hk
    omega
  have horder_zero_of : ∀ x : LaurentSeries K,
      x.coeff 0 ≠ 0 → (∀ k : ℤ, k < 0 → x.coeff k = 0) → x.order = 0 := by
    intro x h0 hneg
    have hne : x ≠ 0 := fun h => h0 (by simp [h])
    have hle : x.order ≤ 0 := by
      by_contra hgt
      push Not at hgt
      exact h0 (HahnSeries.coeff_eq_zero_of_lt_order hgt)
    have hge : 0 ≤ x.order := by
      by_contra hlt
      push Not at hlt
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hne) (hneg x.order hlt)
    exact le_antisymm hle hge
  have htoLaurent_order : ∀ p : PowerSeries K,
      PowerSeries.constantCoeff p ≠ 0 →
      (HahnSeries.ofPowerSeries ℤ K p).order = 0 := by
    intro p hp
    apply horder_zero_of
    · rw [show (0 : ℤ) = (0 : ℕ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
          PowerSeries.coeff_zero_eq_constantCoeff]
      exact hp
    · intro k hk
      exact hofPS_neg p hk
  have hex_ps : ∀ f : (LaurentSeries K)ˣ,
      ∃ p : PowerSeries K,
        HahnSeries.ofPowerSeries ℤ K p = HahnSeries.single (-f.1.order) (1 : K) * f.1 ∧
        PowerSeries.constantCoeff p ≠ 0 := by
    intro f
    set g : LaurentSeries K := HahnSeries.single (-f.1.order) (1 : K) * f.1
    have hg_nonneg : ∀ k : ℤ, k < 0 → g.coeff k = 0 := by
      intro k hk
      change (HahnSeries.single (-f.1.order) (1 : K) * f.1).coeff k = 0
      rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    have hg0 : g.coeff 0 ≠ 0 := by
      change (HahnSeries.single (-f.1.order) (1 : K) * f.1).coeff 0 ≠ 0
      rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, zero_add]
      exact HahnSeries.coeff_order_eq_zero.not.mpr (Units.ne_zero f)
    let p : PowerSeries K := PowerSeries.mk (fun n : ℕ => g.coeff (n : ℤ))
    refine ⟨p, ?_, ?_⟩
    · ext k
      by_cases hk : k < 0
      · rw [hofPS_neg p hk, hg_nonneg k hk]
      · push Not at hk
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
        rw [HahnSeries.ofPowerSeries_apply_coeff]
        simp [p]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simpa [p] using hg0
  have hunit_of_ne0 : ∀ f : (LaurentSeries K)ˣ,
      ∃ u : (PowerSeries K)ˣ,
        Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom u = tUnit ^ (-f.1.order) * f := by
    intro f
    obtain ⟨p, hp, hpc⟩ := hex_ps f
    have hpu : IsUnit p := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hpc)
    refine ⟨hpu.unit, Units.ext ?_⟩
    change HahnSeries.ofPowerSeries ℤ K p = ((tUnit ^ (-f.1.order) : (LaurentSeries K)ˣ) : LaurentSeries K) * f.1
    rw [hp, ht_pow]
  have horder_map_ps : ∀ u : (PowerSeries K)ˣ,
      (HahnSeries.ofPowerSeries ℤ K (u : PowerSeries K)).order = 0 := by
    intro u
    apply htoLaurent_order
    exact isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit)
  have hord_l : ∀ (n : ℤ) (u : (PowerSeries K)ˣ),
      ((tUnit ^ n * Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom u : (LaurentSeries K)ˣ) :
        LaurentSeries K).order = n := by
    intro n u
    rw [Units.val_mul, HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _),
        ht_pow, HahnSeries.order_single (one_ne_zero : (1 : K) ≠ 0),
        show ((Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom u : (LaurentSeries K)ˣ) :
          LaurentSeries K) = HahnSeries.ofPowerSeries ℤ K (u : PowerSeries K) from rfl,
        horder_map_ps u, add_zero]
  let toPS : (LaurentSeries K)ˣ → (PowerSeries K)ˣ := fun f => (hunit_of_ne0 f).choose
  have htoPS_spec : ∀ f : (LaurentSeries K)ˣ,
      Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom (toPS f) = tUnit ^ (-f.1.order) * f :=
    fun f => (hunit_of_ne0 f).choose_spec
  have htoLaurent_inj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  let bwd : Multiplicative ℤ × (PowerSeries K)ˣ →* (LaurentSeries K)ˣ :=
    { toFun := fun p => tUnit ^ p.1.toAdd * Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom p.2
      map_one' := by simp
      map_mul' := fun ⟨n₁, u₁⟩ ⟨n₂, u₂⟩ => by
        change tUnit ^ (n₁.toAdd + n₂.toAdd) *
            Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom (u₁ * u₂) =
          (tUnit ^ n₁.toAdd * Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom u₁) *
          (tUnit ^ n₂.toAdd * Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom u₂)
        rw [zpow_add, map_mul]
        exact mul_mul_mul_comm _ _ _ _ }
  let eB : Multiplicative ℤ × (PowerSeries K)ˣ ≃* (LaurentSeries K)ˣ :=
    MulEquiv.ofBijective bwd (by
      constructor
      · rintro ⟨n₁, u₁⟩ ⟨n₂, u₂⟩ h
        have hord := congrArg (fun f : (LaurentSeries K)ˣ => f.1.order) h
        have hn : n₁.toAdd = n₂.toAdd :=
          (hord_l n₁.toAdd u₁).symm.trans (hord.trans (hord_l n₂.toAdd u₂))
        have hn' : n₁ = n₂ := Multiplicative.toAdd.injective hn
        subst hn'
        have hu : Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom u₁ =
            Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom u₂ :=
          mul_left_cancel h
        have hu' : u₁ = u₂ := Units.ext (htoLaurent_inj (congrArg Units.val hu))
        exact Prod.ext rfl hu'
      · intro f
        refine ⟨(Multiplicative.ofAdd f.1.order, toPS f), ?_⟩
        change tUnit ^ f.1.order * Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom (toPS f) = f
        rw [htoPS_spec f, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul])
  refine ⟨eB.symm, ?_, ?_⟩
  · intro f
    have hback : bwd (eB.symm f) = f := eB.apply_symm_apply f
    have h1 := hord_l (eB.symm f).1.toAdd (eB.symm f).2
    have h2 : (bwd (eB.symm f)).1.order = f.1.order := congrArg (fun x : (LaurentSeries K)ˣ => x.1.order) hback
    exact h1.symm.trans h2
  · intro u
    change bwd (1, u) = _
    simp [bwd]

end OMA.P_mo_82045

open OMA.P_mo_82045

theorem OMA.solution : type_of% @OMA.S_mo_82045.main := by
  intro K _
  obtain ⟨eL, heL_ord, heL_one⟩ := laurentUnitEquiv_spec K
  let eP := psUnitEquiv K
  let e1 := onePlusTEquivSeq K
  have hord_c : ∀ c : Kˣ,
      ((Units.map (algebraMap K (LaurentSeries K)).toMonoidHom c : (LaurentSeries K)ˣ) :
        LaurentSeries K).order = 0 := by
    intro c
    have hval : ((Units.map (algebraMap K (LaurentSeries K)).toMonoidHom c : (LaurentSeries K)ˣ) :
        LaurentSeries K) = HahnSeries.single (0 : ℤ) (c : K) := by
      change algebraMap K (LaurentSeries K) (c : K) = _
      change (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (c : K))) =
        HahnSeries.single (0 : ℤ) (c : K)
      ext k
      by_cases hk : k < 0
      · have h0 : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (c : K))).coeff k = 0 := by
          rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
          rintro ⟨n, _, rfl⟩
          change (n : ℤ) < 0 at hk
          omega
        rw [h0, HahnSeries.coeff_single, if_neg (by omega)]
      · push Not at hk
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C, HahnSeries.coeff_single]
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn]
    rw [hval]
    exact HahnSeries.order_single (Units.ne_zero c)
  have hord_u : ∀ u : diskUnits K, (u.1 : LaurentSeries K).order = 0 := by
    rintro ⟨_, ⟨p, rfl⟩⟩
    have h0 : (HahnSeries.ofPowerSeries ℤ K (p : PowerSeries K)).coeff 0 ≠ 0 := by
      rw [show (0 : ℤ) = (0 : ℕ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
          PowerSeries.coeff_zero_eq_constantCoeff]
      exact isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp p.isUnit)
    have hne : (HahnSeries.ofPowerSeries ℤ K (p : PowerSeries K)) ≠ 0 := fun h => h0 (by simp [h])
    have hle : (HahnSeries.ofPowerSeries ℤ K (p : PowerSeries K)).order ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact h0 (HahnSeries.coeff_eq_zero_of_lt_order hgt)
    have hge : 0 ≤ (HahnSeries.ofPowerSeries ℤ K (p : PowerSeries K)).order := by
      have hneg : ∀ k : ℤ, k < 0 → (HahnSeries.ofPowerSeries ℤ K (p : PowerSeries K)).coeff k = 0 := by
        intro k hk
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
        rintro ⟨n, _, rfl⟩
        change (n : ℤ) < 0 at hk
        omega
      by_contra hlt; push Not at hlt
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hne) (hneg _ hlt)
    exact le_antisymm hle hge
  have hsymm_ord : ∀ (n : ℤ) (u : (PowerSeries K)ˣ),
      (eL.symm (Multiplicative.ofAdd n, u)).1.order = n := by
    intro n u
    have := heL_ord (eL.symm (Multiplicative.ofAdd n, u))
    rw [eL.apply_symm_apply] at this
    exact this.symm
  have hbl_iff : ∀ f g : (LaurentSeries K)ˣ, blRel K f g ↔ f.1.order = g.1.order := by
    intro f g
    constructor
    · rintro ⟨c, u, rfl⟩
      rw [Units.val_mul, Units.val_mul,
          HahnSeries.order_mul (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) (Units.ne_zero _),
          HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _),
          hord_c c, hord_u u, zero_add, add_zero]
    · intro hord
      have hfg : (f * g⁻¹).1.order = 0 := by
        have hg : (g⁻¹ : (LaurentSeries K)ˣ).1.order = -g.1.order := by
          have := HahnSeries.order_mul (Units.ne_zero g) (Units.ne_zero g⁻¹)
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, HahnSeries.order_one] at this
          omega
        rw [Units.val_mul, HahnSeries.order_mul (Units.ne_zero f) (Units.ne_zero g⁻¹), hord, hg, add_neg_cancel]
      have hmem : f * g⁻¹ ∈ diskUnits K := by
        refine ⟨(eL (f * g⁻¹)).2, ?_⟩
        rw [← heL_one (eL (f * g⁻¹)).2]
        have hfst : (eL (f * g⁻¹)).1 = 1 := Multiplicative.toAdd.injective ((heL_ord (f * g⁻¹)).trans hfg)
        calc eL.symm (1, (eL (f * g⁻¹)).2)
            = eL.symm (eL (f * g⁻¹)) := by rw [← hfst]
          _ = f * g⁻¹ := eL.symm_apply_apply _
      refine ⟨1, ⟨f * g⁻¹, hmem⟩, ?_⟩
      simp
  refine ⟨⟨eL⟩, ⟨eP⟩, ⟨eL.trans ((MulEquiv.refl _).prodCongr eP)⟩, ⟨e1⟩, ?_, ?_⟩
  · let fwd : BLPic K → ℤ := Quotient.lift (fun f : (LaurentSeries K)ˣ => f.1.order) (by
      intro f g hfg; exact (hbl_iff f g).mp hfg)
    let bwd : ℤ → BLPic K := fun n =>
      Quotient.mk (blSetoid K) (eL.symm (Multiplicative.ofAdd n, 1))
    refine ⟨{ toFun := fwd
              invFun := bwd
              left_inv := fun q => Quotient.inductionOn q (fun f => by
                apply Quotient.sound
                exact (hbl_iff _ _).mpr (hsymm_ord f.1.order 1))
              right_inv := fun n => hsymm_ord n 1 }⟩
  · intro f hf
    apply Quotient.sound
    exact (hbl_iff _ _).mpr (by rw [hf, Units.val_one, HahnSeries.order_one])
