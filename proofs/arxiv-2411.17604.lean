import OMAStatements.S_arxiv_2411_17604
import Mathlib

open OMA.S_arxiv_2411_17604

private lemma alt_skew {M : Type*} [AddCommGroup M] [Module ℤ M]
    (om : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (halt : ∀ x, om x x = 0) (x y : M) : om x y = -om y x := by
  have h := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
  omega

private lemma exists_primitive_rad {m : ℕ} (om : (Fin (2 * m + 1) → ℤ) →ₗ[ℤ] (Fin (2 * m + 1) → ℤ) →ₗ[ℤ] ℤ)
    (halt : ∀ x, om x x = 0) :
    ∃ v : Fin (2 * m + 1) → ℤ, v ≠ 0 ∧ (∀ y, om v y = 0) ∧
      (∀ (c : ℤ) (x : Fin (2 * m + 1) → ℤ), c ≠ 0 → c • x ∈ Submodule.span ℤ {v} → x ∈ Submodule.span ℤ {v}) := by
  let A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ :=
    Matrix.of fun i j => om (Pi.single j 1) (Pi.single i 1)
  have hskew : A.transpose = -A := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, A]
    exact alt_skew om halt _ _
  let AQ : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℚ := A.map (Int.castRingHom ℚ)
  have hskewQ : AQ.transpose = -AQ := by
    ext i j
    have := congrFun (congrFun hskew i) j
    simpa [AQ, Matrix.map_apply] using congrArg (Int.cast : ℤ → ℚ) this
  have hdet0 : AQ.det = 0 := by
    have h1 : AQ.det = (-AQ).det := by rw [← Matrix.det_transpose, hskewQ]
    rw [Matrix.det_neg, Fintype.card_fin] at h1
    have hodd : (-1 : ℚ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hodd, neg_one_mul] at h1
    linarith
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let D : ℕ := ∏ i : Fin (2 * m + 1), (w i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (w i).pos
  let v0 : Fin (2 * m + 1) → ℤ := fun i => (w i).num * (D / (w i).den : ℕ)
  have hv0_cast : ∀ i, (v0 i : ℚ) = (D : ℚ) * w i := fun i => by
    have hdvd : (w i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    dsimp only [v0]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd (by exact_mod_cast (w i).pos.ne')]
    have := Rat.mul_den_eq_num (w i)
    have hpos : ((w i).den : ℚ) ≠ 0 := by exact_mod_cast (w i).pos.ne'
    field_simp [hpos]; linarith
  have hv0_ne : v0 ≠ 0 := fun hz => hw_ne (funext fun i => by
    have h := hv0_cast i; rw [hz, Pi.zero_apply, Int.cast_zero] at h
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    exact (mul_eq_zero.mp h.symm).resolve_left hD0)
  have hv0_rad : ∀ y, om v0 y = 0 := by
    have hbasis : ∀ i : Fin (2 * m + 1), om v0 (Pi.single i 1) = 0 := fun i => by
      have hv_eq : v0 = ∑ j : Fin (2 * m + 1), v0 j • Pi.single j 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
      have hsum : om v0 (Pi.single i 1) = ∑ j, A i j * v0 j := by
        conv_lhs => rw [hv_eq]
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun j _ => by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]; rfl
      have hsumQ : ((om v0 (Pi.single i 1) : ℤ) : ℚ) = (D : ℚ) * (AQ.mulVec w i) := by
        rw [hsum, Int.cast_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Int.cast_mul, hv0_cast j]; dsimp [AQ]; ring
      have := congrFun hw_ker i; simp [this] at hsumQ
      exact_mod_cast hsumQ
    intro y
    have hy_eq : y = ∑ i : Fin (2 * m + 1), y i • Pi.single i 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
    rw [hy_eq, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, smul_eq_mul, hbasis i, mul_zero]
  let d : ℕ := Finset.univ.gcd fun i : Fin (2 * m + 1) => (v0 i).natAbs
  have hd_pos : 0 < d := by
    by_contra h0; push Not at h0
    have hd0 : d = 0 := Nat.le_zero.mp h0
    apply hv0_ne; funext i
    have : (v0 i).natAbs = 0 := Nat.eq_zero_of_zero_dvd (hd0 ▸ Finset.gcd_dvd (Finset.mem_univ i))
    exact Int.natAbs_eq_zero.mp this
  let v : Fin (2 * m + 1) → ℤ := fun i => v0 i / (d : ℤ)
  have hv_mul : (d : ℤ) • v = v0 := by
    funext i; dsimp only [v, Pi.smul_apply, smul_eq_mul]
    have hdvd : (d : ℤ) ∣ v0 i := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    exact Int.mul_ediv_cancel' hdvd
  have hv_gcd1 : Finset.univ.gcd (fun i : Fin (2 * m + 1) => (v i).natAbs) = 1 := by
    let g' := Finset.univ.gcd fun i : Fin (2 * m + 1) => (v i).natAbs
    have hdvd : d * g' ∣ d := by
      refine Finset.dvd_gcd fun i _ => ?_
      have h1 : g' ∣ (v i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
      have h2 : (v0 i).natAbs = d * (v i).natAbs := by
        have := congrArg Int.natAbs (congrFun hv_mul i)
        simpa [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul] using this.symm
      rw [h2]; exact Nat.mul_dvd_mul_left d h1
    exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left hd_pos).mp (by simpa using hdvd))
  refine ⟨v, fun hz => hv0_ne (by rw [← hv_mul, hz, smul_zero]), fun y => ?_, fun c x hc hmem => ?_⟩
  · have h := hv0_rad y
    rw [← hv_mul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd_pos.ne')
  · rw [Submodule.mem_span_singleton] at hmem ⊢
    obtain ⟨k, hk⟩ := hmem
    have hdvd_k : c.natAbs ∣ k.natAbs := by
      have : ∀ i, c.natAbs ∣ k.natAbs * (v i).natAbs := fun i => by
        have hi := congrFun hk i
        dsimp only [Pi.smul_apply, smul_eq_mul] at hi
        have := congrArg Int.natAbs hi
        simp only [Int.natAbs_mul] at this
        exact ⟨(x i).natAbs, this⟩
      have hgcd : c.natAbs ∣ Finset.univ.gcd (fun i => k.natAbs * (v i).natAbs) :=
        Finset.dvd_gcd fun i _ => this i
      rw [Finset.gcd_mul_left, hv_gcd1, mul_one] at hgcd
      exact by simpa using hgcd
    have hdvd_kZ : c ∣ k := Int.natAbs_dvd_natAbs.mp hdvd_k
    obtain ⟨q, rfl⟩ := hdvd_kZ
    refine ⟨q, ?_⟩
    funext i
    have hi := congrFun hk i
    dsimp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact mul_left_cancel₀ hc (by linear_combination hi)

private lemma exists_splitting_subgroup (N : ℕ) (hN : 0 < N) :
    ∀ (g : ℕ) (om : (Fin (2 * g) → ℤ) →ₗ[ℤ] (Fin (2 * g) → ℤ) →ₗ[ℤ] ℤ),
      (∀ x, om x x = 0) →
      ∃ H : AddSubgroup (Fin (2 * g) → ℤ), H.index ∣ N ^ g ∧ ∀ x ∈ H, ∀ y ∈ H, (N : ℤ) ∣ om x y := by
  intro g
  induction g with
  | zero =>
    intro om _
    refine ⟨⊤, by simp, fun x _ y _ => ?_⟩
    have hx : x = 0 := funext fun i => Fin.elim0 (by simpa using i)
    simp [hx]
  | succ g ih =>
    intro om halt
    let r := 2 * g + 2
    let i0 : Fin (2 * (g + 1)) := ⟨0, by omega⟩
    let e0 : Fin (2 * (g + 1)) → ℤ := Pi.single i0 1
    let φ : (Fin (2 * (g + 1)) → ℤ) →+ ZMod N :=
      (Int.castAddHom (ZMod N)).comp (om e0).toAddMonoidHom
    let H0 : AddSubgroup (Fin (2 * (g + 1)) → ℤ) := φ.ker
    have hH0_mem : ∀ x, x ∈ H0 ↔ (N : ℤ) ∣ om e0 x := fun x => by
      change ((om e0 x : ℤ) : ZMod N) = 0 ↔ (N : ℤ) ∣ om e0 x
      exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
    have he0_H0 : e0 ∈ H0 := (hH0_mem e0).mpr (by simp [halt e0])
    have hH0_idx : H0.index ∣ N := by
      have : NeZero N := ⟨hN.ne'⟩
      have hcard : Nat.card ((Fin (2 * (g + 1)) → ℤ) ⧸ H0) ∣ Nat.card (ZMod N) := by
        rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv]
        exact φ.range.card_addSubgroup_dvd_card
      simpa [AddSubgroup.index, Nat.card_eq_fintype_card, ZMod.card] using hcard
    let tailEmb : (Fin (2 * g + 1) → ℤ) →ₗ[ℤ] (Fin (2 * (g + 1)) → ℤ) :=
      { toFun := fun v j => if hj : j.val = 0 then 0 else v ⟨j.val - 1, by omega⟩
        map_add' := fun u v => by ext j; dsimp; split_ifs <;> simp
        map_smul' := fun c v => by ext j; dsimp; split_ifs <;> simp }
    let tailProj : (Fin (2 * (g + 1)) → ℤ) →ₗ[ℤ] (Fin (2 * g + 1) → ℤ) :=
      { toFun := fun x j => x ⟨j.val + 1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hdecomp : ∀ x : Fin (2 * (g + 1)) → ℤ, x = x i0 • e0 + tailEmb (tailProj x) := by
      intro x; ext j; dsimp [e0, tailEmb, tailProj]
      by_cases hj : j.val = 0
      · have : j = i0 := Fin.ext hj; subst this; simp [i0]
      · have : j ≠ i0 := fun h => hj (congrArg Fin.val h)
        simp [hj, this, show j.val - 1 + 1 = j.val by omega]
    let ψ : (Fin (2 * g + 1) → ℤ) →+ ZMod N := φ.comp tailEmb.toAddMonoidHom
    let H0K : AddSubgroup (Fin (2 * g + 1) → ℤ) := ψ.ker
    have hH0K_idx_pos : 0 < H0K.index := by
      have : NeZero N := ⟨hN.ne'⟩
      have hcard : Nat.card ((Fin (2 * g + 1) → ℤ) ⧸ H0K) ∣ Nat.card (ZMod N) := by
        rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv]
        exact ψ.range.card_addSubgroup_dvd_card
      exact Nat.pos_of_dvd_of_pos (by simpa [AddSubgroup.index, Nat.card_eq_fintype_card, ZMod.card] using hcard) hN
    let K : Submodule ℤ (Fin (2 * g + 1) → ℤ) := H0K.toIntSubmodule
    have hK_fin : Module.finrank ℤ K = 2 * g + 1 := by
      have h1 : Module.finrank ℤ K ≤ 2 * g + 1 := by simpa using Submodule.finrank_le K
      have h2 : 2 * g + 1 ≤ Module.finrank ℤ K := by
        have hpos : (H0K.index : ℤ) ≠ 0 := by exact_mod_cast hH0K_idx_pos.ne'
        let f : (Fin (2 * g + 1) → ℤ) →ₗ[ℤ] K :=
          { toFun := fun x => ⟨(H0K.index : ℤ) • x, by
              change H0K.index • x ∈ H0K; exact_mod_cast AddSubgroup.nsmul_index_mem H0K x⟩
            map_add' := fun x y => Subtype.ext (smul_add _ _ _)
            map_smul' := fun c x => Subtype.ext (smul_comm _ _ _) }
        have hfinj : Function.Injective f := fun x y h => by
          ext j; have := congrFun (congrArg Subtype.val h) j; exact mul_left_cancel₀ hpos this
        simpa using LinearMap.finrank_le_finrank_of_injective hfinj
      omega
    let bK : Module.Basis (Fin (2 * g + 1)) ℤ K := Module.finBasisOfFinrankEq ℤ K hK_fin
    let isoK : (Fin (2 * g + 1) → ℤ) ≃ₗ[ℤ] K := bK.equivFun.symm
    let embK : (Fin (2 * g + 1) → ℤ) →ₗ[ℤ] (Fin (2 * (g + 1)) → ℤ) :=
      tailEmb.comp (K.subtype.comp isoK.toLinearMap)
    let omK : (Fin (2 * g + 1) → ℤ) →ₗ[ℤ] (Fin (2 * g + 1) → ℤ) →ₗ[ℤ] ℤ :=
      LinearMap.compl₂ (om.comp embK) embK
    have haltK : ∀ x, omK x x = 0 := fun x => halt (embK x)
    obtain ⟨v, hv_ne, hv_rad, hv_prim⟩ := exists_primitive_rad omK haltK
    let Sv : Submodule ℤ (Fin (2 * g + 1) → ℤ) := Submodule.span ℤ {v}
    let Q := (Fin (2 * g + 1) → ℤ) ⧸ Sv
    have : Module.IsTorsionFree ℤ Q := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro c q hcq
      induction q using Submodule.Quotient.induction_on with | H x =>
      by_cases hc : c = 0
      · exact Or.inl hc
      · right
        have hmk : Submodule.Quotient.mk (p := Sv) (c • x) = 0 := by
          rw [Submodule.Quotient.mk_smul]; exact hcq
        rw [Submodule.Quotient.mk_eq_zero] at hmk
        exact (Submodule.Quotient.mk_eq_zero Sv).mpr (hv_prim c x hc hmk)
    have hQ_free : Module.Free ℤ ((Fin (2 * g + 1) → ℤ) ⧸ Sv) :=
      Module.free_of_finite_type_torsion_free'
    have hQ_fin : Module.finrank ℤ Q = 2 * g := by
      have hsum : Module.finrank ℤ Q + Module.finrank ℤ Sv = Module.finrank ℤ (Fin (2 * g + 1) → ℤ) :=
        Submodule.finrank_quotient_add_finrank Sv
      have hSv : Module.finrank ℤ Sv = 1 := by
        let eSv : ℤ ≃ₗ[ℤ] Sv := LinearEquiv.ofBijective
          (LinearMap.toSpanSingleton ℤ _ v |>.codRestrict Sv fun c => Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
          ⟨fun c1 c2 h => by
            have := congrArg Subtype.val h
            dsimp only [LinearMap.codRestrict_apply, LinearMap.toSpanSingleton_apply] at this
            by_contra hne
            have h0 : (c1 - c2) • v = 0 := by
              rw [sub_smul]
              exact sub_eq_zero.mpr this
            exact hv_ne ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)),
           fun ⟨w, hw⟩ => by
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
            exact ⟨c, rfl⟩⟩
        rw [← LinearEquiv.finrank_eq eSv, Module.finrank_self]
      rw [Module.finrank_fin_fun] at hsum
      omega
    let bQ : Module.Basis (Fin (2 * g)) ℤ Q := Module.finBasisOfFinrankEq ℤ Q hQ_fin
    -- Descend omK to Q
    have hker_left : Sv ≤ LinearMap.ker omK := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact LinearMap.ext fun y => hv_rad y
    let omQ1 : Q →ₗ[ℤ] (Fin (2 * g + 1) → ℤ) →ₗ[ℤ] ℤ := Sv.liftQ omK hker_left
    have hker_right : ∀ q : Q, Sv ≤ LinearMap.ker (omQ1 q) := fun q => by
      induction q using Submodule.Quotient.induction_on with | H x =>
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      change omK x v = 0
      rw [alt_skew omK haltK x v, hv_rad x, neg_zero]
    let omQ : Q →ₗ[ℤ] Q →ₗ[ℤ] ℤ :=
      { toFun := fun q => Sv.liftQ (omQ1 q) (hker_right q)
        map_add' := fun q1 q2 => LinearMap.ext fun q => by
          induction q using Submodule.Quotient.induction_on with | H y => simp
        map_smul' := fun c q => LinearMap.ext fun q' => by
          induction q' using Submodule.Quotient.induction_on with | H y => simp }
    let omQ' : (Fin (2 * g) → ℤ) →ₗ[ℤ] (Fin (2 * g) → ℤ) →ₗ[ℤ] ℤ :=
      LinearMap.compl₂ (omQ.comp bQ.equivFun.symm.toLinearMap) bQ.equivFun.symm.toLinearMap
    have haltQ' : ∀ w, omQ' w w = 0 := fun w => by
      have hq : ∀ q : Q, omQ q q = 0 := fun q => by
        induction q using Submodule.Quotient.induction_on with | H x => exact haltK x
      exact hq _
    obtain ⟨H'', hH''_idx, hH''_spl⟩ := ih omQ' haltQ'
    -- Construct H = {x ∈ H0 | gmap x hx ∈ H''}
    let tailMem : ∀ x, x ∈ H0 → tailProj x ∈ K := fun x hx => by
      change tailEmb (tailProj x) ∈ H0
      have h2 : tailEmb (tailProj x) = x - x i0 • e0 := eq_sub_of_add_eq' (hdecomp x).symm
      rw [h2]; exact H0.sub_mem hx (H0.zsmul_mem he0_H0 _)
    let gmap : ∀ x, x ∈ H0 → (Fin (2 * g) → ℤ) := fun x hx =>
      bQ.equivFun (Sv.mkQ (isoK.symm ⟨tailProj x, tailMem x hx⟩))
    have hgmap_zero : gmap 0 H0.zero_mem = 0 := by
      dsimp only [gmap]
      have h0 : (⟨tailProj 0, tailMem 0 H0.zero_mem⟩ : K) = 0 := Subtype.ext (map_zero tailProj)
      rw [h0, map_zero, map_zero, map_zero]
    have hgmap_add : ∀ x hx y hy, gmap (x + y) (H0.add_mem hx hy) = gmap x hx + gmap y hy := by
      intro x hx y hy; dsimp only [gmap]
      have ha : (⟨tailProj (x + y), tailMem (x + y) (H0.add_mem hx hy)⟩ : K) =
          ⟨tailProj x, tailMem x hx⟩ + ⟨tailProj y, tailMem y hy⟩ := Subtype.ext (map_add tailProj x y)
      rw [ha, map_add, map_add, map_add]
    have hgmap_neg : ∀ x hx, gmap (-x) (H0.neg_mem hx) = -gmap x hx := by
      intro x hx; dsimp only [gmap]
      have hn : (⟨tailProj (-x), tailMem (-x) (H0.neg_mem hx)⟩ : K) =
          -⟨tailProj x, tailMem x hx⟩ := Subtype.ext (map_neg tailProj x)
      rw [hn, map_neg, map_neg, map_neg]
    let H : AddSubgroup (Fin (2 * (g + 1)) → ℤ) :=
      { carrier := {x | ∃ hx : x ∈ H0, gmap x hx ∈ H''}
        zero_mem' := ⟨H0.zero_mem, by rw [hgmap_zero]; exact H''.zero_mem⟩
        add_mem' := fun {x y} ⟨hx, hx'⟩ ⟨hy, hy'⟩ =>
          ⟨H0.add_mem hx hy, by rw [hgmap_add x hx y hy]; exact H''.add_mem hx' hy'⟩
        neg_mem' := fun {x} ⟨hx, hx'⟩ =>
          ⟨H0.neg_mem hx, by rw [hgmap_neg x hx]; exact H''.neg_mem hx'⟩ }
    have hH_le : H ≤ H0 := fun _ hx => hx.1
    have hrel_idx : H.relIndex H0 = H''.index := by
      let f : H0 →+ (Fin (2 * g) → ℤ) :=
        { toFun := fun x => gmap x.1 x.2
          map_zero' := hgmap_zero
          map_add' := fun x y => hgmap_add x.1 x.2 y.1 y.2 }
      have hf_surj : Function.Surjective f := fun w => by
        obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective Sv (bQ.equivFun.symm w)
        refine ⟨⟨tailEmb (isoK u).1, (isoK u).2⟩, ?_⟩
        have htp : tailProj (tailEmb (isoK u).1) = (isoK u).1 := by ext j; simp [tailProj, tailEmb]
        change gmap (tailEmb (isoK u).1) (isoK u).2 = w
        dsimp only [gmap]
        have heq : (⟨tailProj (tailEmb (isoK u).1), tailMem (tailEmb (isoK u).1) (isoK u).2⟩ : K) = isoK u := Subtype.ext htp
        rw [heq, LinearEquiv.symm_apply_apply, Submodule.mkQ_apply, hu, LinearEquiv.apply_symm_apply]
      have hcomap : H.addSubgroupOf H0 = H''.comap f := by
        ext x
        constructor
        · rintro ⟨hx0, hx'⟩; exact hx'
        · intro hx'; exact ⟨x.2, hx'⟩
      rw [AddSubgroup.relIndex, hcomap, AddSubgroup.index_comap_of_surjective H'' hf_surj]
    refine ⟨H, ?_, ?_⟩
    · have hmul : H.index = H.relIndex H0 * H0.index := (AddSubgroup.relIndex_mul_index hH_le).symm
      rw [hmul, hrel_idx, pow_succ]
      exact Nat.mul_dvd_mul hH''_idx hH0_idx
    · rintro x ⟨hx0, hx'⟩ y ⟨hy0, hy'⟩
      have htx : (N : ℤ) ∣ om e0 (tailEmb (tailProj y)) := by
        have h2 : tailEmb (tailProj y) = y - y i0 • e0 := eq_sub_of_add_eq' (hdecomp y).symm
        rw [h2]; exact (hH0_mem _).mp (H0.sub_mem hy0 (H0.zsmul_mem he0_H0 _))
      have hty : (N : ℤ) ∣ om (tailEmb (tailProj x)) e0 := by
        rw [alt_skew om halt]
        have h2 : tailEmb (tailProj x) = x - x i0 • e0 := eq_sub_of_add_eq' (hdecomp x).symm
        exact dvd_neg.mpr ((hH0_mem _).mp (by rw [h2]; exact H0.sub_mem hx0 (H0.zsmul_mem he0_H0 _)))
      have hmid : (N : ℤ) ∣ om (tailEmb (tailProj x)) (tailEmb (tailProj y)) := by
        have h := hH''_spl (gmap x hx0) hx' (gmap y hy0) hy'
        dsimp only [omQ', LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          gmap, omQ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply] at h
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
          Submodule.liftQ_apply, Submodule.liftQ_apply] at h
        dsimp only [omK, LinearMap.compl₂_apply, LinearMap.comp_apply, embK, Submodule.coe_subtype,
          LinearEquiv.coe_toLinearMap] at h
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
        exact h
      have heq : om x y =
          y i0 * om (tailEmb (tailProj x)) e0 +
          x i0 * om e0 (tailEmb (tailProj y)) +
          om (tailEmb (tailProj x)) (tailEmb (tailProj y)) := by
        calc om x y = om (x i0 • e0 + tailEmb (tailProj x)) (y i0 • e0 + tailEmb (tailProj y)) := by
              rw [← hdecomp x, ← hdecomp y]
          _ = _ := by
              simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, halt e0]
              ring
      rw [heq]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hty _) (dvd_mul_of_dvd_right htx _)) hmid

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17604.main := by
  intro g N hN
  constructor
  · intro om halt
    let e : Lat g ≃ₗ[ℤ] (Fin (2 * g) → ℤ) :=
      LinearEquiv.funCongrLeft ℤ ℤ ((finSumFinEquiv.trans (Equiv.cast (by congr 1; omega))).symm)
    let om' : (Fin (2 * g) → ℤ) →ₗ[ℤ] (Fin (2 * g) → ℤ) →ₗ[ℤ] ℤ :=
      LinearMap.compl₂ (om.comp e.symm.toLinearMap) e.symm.toLinearMap
    obtain ⟨H', hidx, hspl⟩ := exists_splitting_subgroup N hN g om' (fun v => halt (e.symm v))
    let H : AddSubgroup (Lat g) := H'.comap e.toAddMonoidHom
    refine ⟨H, ?_, fun x hx y hy => by simpa [om'] using hspl (e x) hx (e y) hy⟩
    rw [AddSubgroup.index_comap_of_surjective H' e.surjective]; exact hidx
  · let om : OMA.S_arxiv_2411_17604.Lat g →ₗ[ℤ] OMA.S_arxiv_2411_17604.Lat g →ₗ[ℤ] ℤ :=
      { toFun := fun x =>
          { toFun := fun y => ∑ i : Fin g, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))
            map_add' := fun y1 y2 => by
              simp only [Pi.add_apply, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
            map_smul' := fun c y => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring }
        map_add' := fun x1 x2 => LinearMap.ext fun y => by
          change ∑ i, ((x1 (.inl i) + x2 (.inl i)) * y (.inr i) - (x1 (.inr i) + x2 (.inr i)) * y (.inl i)) =
            (∑ i, (x1 (.inl i) * y (.inr i) - x1 (.inr i) * y (.inl i))) +
            (∑ i, (x2 (.inl i) * y (.inr i) - x2 (.inr i) * y (.inl i)))
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        map_smul' := fun c x => LinearMap.ext fun y => by
          change ∑ i, ((c * x (.inl i)) * y (.inr i) - (c * x (.inr i)) * y (.inl i)) =
            c * ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    refine ⟨om, fun _ _ => rfl, fun x => by simp [om, mul_comm], fun H hspl => ?_⟩
    by_cases hinf : H.index = 0
    · simp [hinf]
    let M : Submodule ℤ (OMA.S_arxiv_2411_17604.Lat g) := H.toIntSubmodule
    have hM_fin : Module.finrank ℤ M = 2 * g := by
      have h1 : Module.finrank ℤ M ≤ 2 * g := by
        simpa [OMA.S_arxiv_2411_17604.Lat, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, two_mul] using Submodule.finrank_le M
      have h2 : 2 * g ≤ Module.finrank ℤ M := by
        have hpos : (H.index : ℤ) ≠ 0 := by exact_mod_cast hinf
        let f : OMA.S_arxiv_2411_17604.Lat g →ₗ[ℤ] M :=
          { toFun := fun x => ⟨(H.index : ℤ) • x, by
              change H.index • x ∈ H; exact_mod_cast AddSubgroup.nsmul_index_mem H x⟩
            map_add' := fun x y => Subtype.ext (smul_add _ _ _)
            map_smul' := fun c x => Subtype.ext (smul_comm _ _ _) }
        have hfinj : Function.Injective f := fun x y h => by
          ext j; have := congrFun (congrArg Subtype.val h) j; exact mul_left_cancel₀ hpos this
        simpa [OMA.S_arxiv_2411_17604.Lat, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, two_mul] using
          LinearMap.finrank_le_finrank_of_injective hfinj
      omega
    let bM : Module.Basis (Fin g ⊕ Fin g) ℤ M :=
      (Module.finBasisOfFinrankEq ℤ M hM_fin).reindex ((finSumFinEquiv.trans (Equiv.cast (by congr 1; omega))).symm)
    let B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := Matrix.of fun i j => (bM j).1 i
    let J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := Matrix.fromBlocks 0 1 (-1) 0
    have hdetJ : J.det = 1 := by
      let U : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := Matrix.fromBlocks 1 1 0 1
      have hU : U.det = 1 := by
        dsimp only [U]; rw [Matrix.det_fromBlocks_zero₂₁]; simp
      have hprod : U * J * U = Matrix.fromBlocks (-1) 0 (-1) (-1) := by
        dsimp only [U, J]
        rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp
      have h := congrArg Matrix.det hprod
      rw [Matrix.det_mul, Matrix.det_mul, hU, one_mul, mul_one,
        Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg, Matrix.det_one, Fintype.card_fin] at h
      calc J.det = (-1 : ℤ) ^ g * 1 * ((-1 : ℤ) ^ g * 1) := h
        _ = ((-1 : ℤ) * (-1 : ℤ)) ^ g := by rw [mul_one, ← mul_pow]
        _ = 1 := by norm_num
    have hGram : ∀ a b, (B.transpose * J * B) a b = om (bM a).1 (bM b).1 := by
      intro a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, B, J,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.one_apply, Matrix.neg_apply, mul_zero, Finset.sum_const_zero,
        add_zero, zero_add, mul_ite, mul_one, mul_neg, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Finset.sum_mul, om, LinearMap.coe_mk, AddHom.coe_mk]
      have hterm : ∑ x : Fin g, (∑ i : Fin g, (if i = x then -(bM a).1 (.inr i) else 0)) * (bM b).1 (.inl x) =
          -∑ i : Fin g, (bM a).1 (.inr i) * (bM b).1 (.inl i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_ite_eq' Finset.univ x (fun i => -(bM a).1 (.inr i))]
        simp
      rw [show ∑ x : Fin g, ∑ i : Fin g, (-(if i = x then (bM a).1 (.inr i) else 0)) * (bM b).1 (.inl x) =
            ∑ x : Fin g, (∑ i : Fin g, (if i = x then -(bM a).1 (.inr i) else 0)) * (bM b).1 (.inl x) from
            Finset.sum_congr rfl fun x _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring,
          hterm, Finset.sum_sub_distrib]
      ring
    have hdvd_entry : ∀ a b, (N : ℤ) ∣ (B.transpose * J * B) a b := fun a b => by
      rw [hGram]; exact hspl _ (bM a).2 _ (bM b).2
    let A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
      Matrix.of fun a b => Classical.choose (hdvd_entry a b)
    have hmat : B.transpose * J * B = (N : ℤ) • A := by
      ext a b; exact Classical.choose_spec (hdvd_entry a b)
    have hdet_eq : B.det ^ 2 = ((N ^ g : ℕ) : ℤ) ^ 2 * A.det := by
      have h := congrArg Matrix.det hmat
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetJ, mul_one,
        Matrix.det_smul, Fintype.card_sum, Fintype.card_fin] at h
      calc B.det ^ 2 = B.det * B.det := sq B.det
        _ = (N : ℤ) ^ (g + g) * A.det := h
        _ = ((N ^ g : ℕ) : ℤ) ^ 2 * A.det := by push_cast; ring
    have hdetB_eq : B.det.natAbs = H.index := by
      rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin g ⊕ Fin g)) H bM]
      rfl
    have hdvd_sq : (N ^ g) ^ 2 ∣ H.index ^ 2 := by
      rw [← hdetB_eq]
      have hdvdZ : (((N ^ g) ^ 2 : ℕ) : ℤ) ∣ B.det ^ 2 := ⟨A.det, by push_cast at hdet_eq ⊢; exact hdet_eq⟩
      have hdvdN : ((N ^ g) ^ 2 : ℕ) ∣ (B.det ^ 2).natAbs := Int.natCast_dvd.mp hdvdZ
      rwa [Int.natAbs_pow] at hdvdN
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd_sq
