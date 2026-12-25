import OMAStatements.S_mo_356427
import Mathlib

open OMA.S_mo_356427

namespace OMAMo356427Proof

private lemma descent_part (k P V : Type) [Field k] [Group P] [AddCommGroup V] [Module k V]
    (M N : Subgroup P) (π : P →* (V →ₗ[k] V))
    (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N) :
    (∀ n : N, ∀ w ∈ jacquetSub k N π, π n.val w ∈ jacquetSub k N π) ∧
    (∀ m : M, ∀ w ∈ jacquetSub k N π, π m.val w ∈ jacquetSub k N π) ∧
    (∃ πN : M →* (Jacquet k N π →ₗ[k] Jacquet k N π),
      (∀ m : M, ∀ v : V, πN m (Submodule.Quotient.mk v) = Submodule.Quotient.mk (π m.val v)) ∧
      (∀ (W : Type) [AddCommGroup W] [Module k W] (σ : M →* (W →ₗ[k] W)),
        (∀ f : V →ₗ[k] W, (∀ n : N, ∀ v : V, f (π n.val v) = f v) →
          (∀ m : M, ∀ v : V, f (π m.val v) = σ m (f v)) →
          ∃! fbar : Jacquet k N π →ₗ[k] W,
            (∀ v : V, fbar (Submodule.Quotient.mk v) = f v) ∧
            (∀ m : M, ∀ x : Jacquet k N π, fbar (πN m x) = σ m (fbar x))))) := by
  have hmem_gen : ∀ (v : V) (n : N), v - π n.val v ∈ jacquetSub k N π := fun v n =>
    Submodule.subset_span ⟨v, n, rfl⟩
  have hNstab : ∀ n : N, ∀ w ∈ jacquetSub k N π, π n.val w ∈ jacquetSub k N π := by
    intro n w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨v, n', rfl⟩
      have h : π n.val (v - π n'.val v) = (v - π (n * n').val v) - (v - π n.val v) := by
        rw [map_sub, Subgroup.coe_mul, map_mul, Module.End.mul_apply]; abel
      rw [h]
      exact (jacquetSub k N π).sub_mem (hmem_gen v (n * n')) (hmem_gen v n)
    · rw [map_zero]; exact (jacquetSub k N π).zero_mem
    · intro a b _ _ ha hb; rw [map_add]; exact (jacquetSub k N π).add_mem ha hb
    · intro r a _ ha; rw [map_smul]; exact (jacquetSub k N π).smul_mem r ha
  have hMstab : ∀ m : M, ∀ w ∈ jacquetSub k N π, π m.val w ∈ jacquetSub k N π := by
    intro m w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨v, n, rfl⟩
      let n' : N := ⟨m.val * n.val * m.val⁻¹, hnorm m.val m.prop n.val n.prop⟩
      have h : π m.val (v - π n.val v) = π m.val v - π n'.val (π m.val v) := by
        rw [map_sub]; congr 1
        have : n'.val * m.val = m.val * n.val := by
          dsimp [n']; rw [mul_assoc, inv_mul_cancel, mul_one]
        rw [← Module.End.mul_apply, ← map_mul, ← this, map_mul, Module.End.mul_apply]
      rw [h]; exact hmem_gen (π m.val v) n'
    · rw [map_zero]; exact (jacquetSub k N π).zero_mem
    · intro a b _ _ ha hb; rw [map_add]; exact (jacquetSub k N π).add_mem ha hb
    · intro r a _ ha; rw [map_smul]; exact (jacquetSub k N π).smul_mem r ha
  let πN_lin (m : M) : Jacquet k N π →ₗ[k] Jacquet k N π :=
    Submodule.mapQ (jacquetSub k N π) (jacquetSub k N π) (π m.val)
      (fun w hw => hMstab m w hw)
  let πN : M →* (Jacquet k N π →ₗ[k] Jacquet k N π) :=
    { toFun := πN_lin
      map_one' := by
        apply LinearMap.ext; intro x
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (π (1 : P) v) = Submodule.Quotient.mk v
        simp [map_one]
      map_mul' := fun m1 m2 => by
        apply LinearMap.ext; intro x
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (π (m1.val * m2.val) v) =
          Submodule.Quotient.mk (π m1.val (π m2.val v))
        rw [map_mul, Module.End.mul_apply] }
  refine ⟨hNstab, hMstab, πN, fun _ _ => rfl, ?_⟩
  intro W _ _ σ f hfN hfM
  have hker : jacquetSub k N π ≤ LinearMap.ker f := by
    rw [jacquetSub, Submodule.span_le]
    rintro _ ⟨v, n, rfl⟩
    show f (v - π n.val v) = 0
    rw [map_sub, hfN n v, sub_self]
  let fbar : Jacquet k N π →ₗ[k] W := Submodule.liftQ (jacquetSub k N π) f hker
  refine ⟨fbar, ⟨fun _ => rfl, fun m x => ?_⟩, ?_⟩
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change f (π m.val v) = σ m (f v)
    exact hfM m v
  · rintro g ⟨hg, _⟩
    apply LinearMap.ext; intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact hg v

private lemma finite_exact_part (k P V : Type) [Field k] [Group P] [AddCommGroup V] [Module k V]
    (N : Subgroup P) [Fintype N] (π : P →* (V →ₗ[k] V))
    (hcard : (Fintype.card N : k) ≠ 0) :
    (∃ e : V →ₗ[k] V,
      e.comp e = e ∧
      LinearMap.ker e = jacquetSub k N π ∧
      (∀ v : V, e v ∈ invSub k N π) ∧
      (∀ w : V, (∀ n : N, π n.val w = w) → e w = w) ∧
      Nonempty (invSub k N π ≃ₗ[k] Jacquet k N π)) ∧
    (∀ (U W : Type) [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
      (πU : P →* (U →ₗ[k] U)) (πW : P →* (W →ₗ[k] W))
      (ι : U →ₗ[k] V) (ρ : V →ₗ[k] W),
      Function.Injective ι → Function.Surjective ρ → LinearMap.range ι = LinearMap.ker ρ →
      (∀ n : N, ∀ u : U, ι (πU n.val u) = π n.val (ι u)) →
      (∀ n : N, ∀ v : V, ρ (π n.val v) = πW n.val (ρ v)) →
      ∃ (ιbar : Jacquet k N πU →ₗ[k] Jacquet k N π) (ρbar : Jacquet k N π →ₗ[k] Jacquet k N πW),
        (∀ u : U, ιbar (Submodule.Quotient.mk u) = Submodule.Quotient.mk (ι u)) ∧
        (∀ v : V, ρbar (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ v)) ∧
        Function.Injective ιbar ∧ Function.Surjective ρbar ∧ LinearMap.range ιbar = LinearMap.ker ρbar) := by
  let avg {X : Type} [AddCommGroup X] [Module k X] (πX : P →* (X →ₗ[k] X)) : X →ₗ[k] X :=
    (Fintype.card N : k)⁻¹ • ∑ n : N, πX n.val
  have havg_fix : ∀ {X : Type} [AddCommGroup X] [Module k X] (πX : P →* (X →ₗ[k] X))
      (n : N) (x : X), πX n.val (avg πX x) = avg πX x := by
    intro X _ _ πX n x
    simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_bij (fun m _ => n * m) (fun _ _ => Finset.mem_univ _)
      (fun m1 _ m2 _ h => mul_left_cancel h)
      (fun m _ => ⟨n⁻¹ * m, Finset.mem_univ _, mul_inv_cancel_left n m⟩)
      (fun m _ => by rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply])
  have havg_on_inv : ∀ {X : Type} [AddCommGroup X] [Module k X] (πX : P →* (X →ₗ[k] X))
      (w : X), (∀ n : N, πX n.val w = w) → avg πX w = w := by
    intro X _ _ πX w hw
    simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply]
    have hs : ∑ n : N, πX n.val w = (Fintype.card N : k) • w := by
      calc ∑ n : N, πX n.val w = ∑ _n : N, w := Finset.sum_congr rfl fun n _ => hw n
        _ = (Fintype.card N : ℕ) • w := by rw [Finset.sum_const, Finset.card_univ]
        _ = (Fintype.card N : k) • w := (Nat.cast_smul_eq_nsmul k _ _).symm
    rw [hs, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have havg_idem : ∀ {X : Type} [AddCommGroup X] [Module k X] (πX : P →* (X →ₗ[k] X)),
      (avg πX).comp (avg πX) = avg πX := by
    intro X _ _ πX; apply LinearMap.ext; intro x
    exact havg_on_inv πX (avg πX x) (fun n => havg_fix πX n x)
  have havg_ker : ∀ {X : Type} [AddCommGroup X] [Module k X] (πX : P →* (X →ₗ[k] X)),
      LinearMap.ker (avg πX) = jacquetSub k N πX := by
    intro X _ _ πX; apply le_antisymm
    · intro x hx
      have h0 : avg πX x = 0 := hx
      have hsub : x = (Fintype.card N : k)⁻¹ • ∑ n : N, (x - πX n.val x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul k, smul_sub, smul_smul, inv_mul_cancel₀ hcard, one_smul]
        rw [show (Fintype.card N : k)⁻¹ • ∑ n : N, πX n.val x = avg πX x by
          simp [avg, LinearMap.smul_apply, LinearMap.sum_apply], h0, sub_zero]
      rw [hsub]
      exact (jacquetSub k N πX).smul_mem _
        ((jacquetSub k N πX).sum_mem fun n _ => Submodule.subset_span ⟨x, n, rfl⟩)
    · rw [jacquetSub, Submodule.span_le]
      rintro _ ⟨x, n, rfl⟩
      show avg πX (x - πX n.val x) = 0
      rw [map_sub, sub_eq_zero]
      simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply]
      congr 1
      calc ∑ m : N, πX m.val x
          = ∑ m : N, πX (m * n).val x :=
            (Finset.sum_bij (fun m _ => m * n) (fun _ _ => Finset.mem_univ _)
              (fun m1 _ m2 _ h => mul_right_cancel h)
              (fun m _ => ⟨m * n⁻¹, Finset.mem_univ _, inv_mul_cancel_right m n⟩)
              (fun _ _ => rfl)).symm
        _ = ∑ m : N, πX m.val (πX n.val x) :=
            Finset.sum_congr rfl fun m _ => by rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  have havg_equiv : ∀ {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
      (πX : P →* (X →ₗ[k] X)) (πY : P →* (Y →ₗ[k] Y)) (f : X →ₗ[k] Y),
      (∀ n : N, ∀ x : X, f (πX n.val x) = πY n.val (f x)) →
      ∀ x : X, f (avg πX x) = avg πY (f x) := by
    intro X Y _ _ _ _ πX πY f hf x
    simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun n _ => hf n x
  refine ⟨⟨avg π, havg_idem π, havg_ker π,
    fun v n => havg_fix π n v,
    fun w hw => havg_on_inv π w hw, ?_⟩, ?_⟩
  · let toQ : invSub k N π →ₗ[k] Jacquet k N π := (Submodule.mkQ (jacquetSub k N π)).comp (invSub k N π).subtype
    let fromQ : Jacquet k N π →ₗ[k] invSub k N π :=
      Submodule.liftQ (jacquetSub k N π)
        { toFun := fun v => ⟨avg π v, fun n => havg_fix π n v⟩
          map_add' := fun a b => Subtype.ext (map_add _ a b)
          map_smul' := fun r a => Subtype.ext (map_smul _ r a) }
        (by intro v hv; apply Subtype.ext; change avg π v = 0; change v ∈ LinearMap.ker (avg π); rwa [havg_ker π])
    refine ⟨LinearEquiv.ofLinearMap toQ fromQ ?_ ?_⟩
    · apply LinearMap.ext; intro x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      apply (Submodule.Quotient.eq (jacquetSub k N π)).mpr
      change avg π v - v ∈ jacquetSub k N π
      rw [← havg_ker π]
      show avg π (avg π v - v) = 0
      rw [map_sub, show avg π (avg π v) = avg π v from LinearMap.congr_fun (havg_idem π) v, sub_self]
    · apply LinearMap.ext; intro ⟨w, hw⟩
      exact Subtype.ext (havg_on_inv π w hw)
  · intro U W _ _ _ _ πU πW ι ρ hι hρ hexact hιeq hρeq
    have hkerU : jacquetSub k N πU ≤ LinearMap.ker ((Submodule.mkQ (jacquetSub k N π)).comp ι) := by
      rw [jacquetSub, Submodule.span_le]; rintro _ ⟨u, n, rfl⟩
      show Submodule.Quotient.mk (ι (u - πU n.val u)) = 0
      rw [map_sub, hιeq n u]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨ι u, n, rfl⟩)
    have hkerV : jacquetSub k N π ≤ LinearMap.ker ((Submodule.mkQ (jacquetSub k N πW)).comp ρ) := by
      rw [jacquetSub, Submodule.span_le]; rintro _ ⟨v, n, rfl⟩
      show Submodule.Quotient.mk (ρ (v - π n.val v)) = 0
      rw [map_sub, hρeq n v]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨ρ v, n, rfl⟩)
    let ιbar : Jacquet k N πU →ₗ[k] Jacquet k N π := Submodule.liftQ _ _ hkerU
    let ρbar : Jacquet k N π →ₗ[k] Jacquet k N πW := Submodule.liftQ _ _ hkerV
    refine ⟨ιbar, ρbar, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · rw [injective_iff_map_eq_zero]; intro x hx
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have hmem : ι u ∈ jacquetSub k N π := (Submodule.Quotient.mk_eq_zero _).mp hx
      have he0 : avg π (ι u) = 0 := by change ι u ∈ LinearMap.ker (avg π); rwa [havg_ker π]
      rw [← havg_equiv πU π ι hιeq u] at he0
      have hu0 : avg πU u = 0 := hι (he0.trans (map_zero ι).symm)
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((havg_ker πU) ▸ hu0)
    · intro y
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨v, rfl⟩ := hρ w
      exact ⟨Submodule.Quotient.mk v, rfl⟩
    · apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        show Submodule.Quotient.mk (ρ (ι u)) = 0
        have : ρ (ι u) = 0 := by
          have hmem : ι u ∈ LinearMap.range ι := ⟨u, rfl⟩
          rw [hexact] at hmem; exact hmem
        rw [this]; rfl
      · intro x hx
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        have hmem : ρ v ∈ jacquetSub k N πW := (Submodule.Quotient.mk_eq_zero _).mp hx
        have he0 : avg πW (ρ v) = 0 := by change ρ v ∈ LinearMap.ker (avg πW); rwa [havg_ker πW]
        rw [← havg_equiv π πW ρ hρeq v] at he0
        have hrange : avg π v ∈ LinearMap.range ι := by rw [hexact]; exact he0
        obtain ⟨u, hu⟩ := hrange
        refine ⟨Submodule.Quotient.mk u, ?_⟩
        apply (Submodule.Quotient.eq (jacquetSub k N π)).mpr
        rw [← havg_ker π]
        show avg π (ι u - v) = 0
        rw [map_sub, hu, show avg π (avg π v) = avg π v from LinearMap.congr_fun (havg_idem π) v, sub_self]

private lemma gl2_borel_part (k : Type) [Field k] (U : Submodule k (Fin 2 → k))
    (hU : U = Submodule.span k { w : Fin 2 → k | ∃ (v : Fin 2 → k) (u : k), w = v - Matrix.mulVec (borelUnip k u) v }) :
    (∀ v : Fin 2 → k, v ∈ U ↔ v 1 = 0) ∧
    (∃ q : ((Fin 2 → k) ⧸ U) ≃ₗ[k] k, ∀ (v : Fin 2 → k), q (Submodule.Quotient.mk v) = v 1) ∧
    (∀ (t1 t2 : k) (v : Fin 2 → k), (Matrix.mulVec (borelDiag k t1 t2) v) 1 = t2 * v 1) := by
  have hmem : ∀ v : Fin 2 → k, v ∈ U ↔ v 1 = 0 := by
    intro v; rw [hU]; constructor
    · intro hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨w, u, rfl⟩
        simp [borelUnip]
      · rfl
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro r a _ ha; simp [ha]
    · intro hv1
      let e1 : Fin 2 → k := fun i => if i = 1 then 1 else 0
      have hgen : e1 - Matrix.mulVec (borelUnip k (-v 0)) e1 = v := by
        funext i; fin_cases i
        · simp [e1, borelUnip]
        · simp [e1, borelUnip, hv1]
      rw [← hgen]; exact Submodule.subset_span ⟨e1, -v 0, rfl⟩
  let proj : (Fin 2 → k) →ₗ[k] k := LinearMap.proj 1
  have hker : U ≤ LinearMap.ker proj := fun v hv => (hmem v).mp hv
  let qHom : ((Fin 2 → k) ⧸ U) →ₗ[k] k := Submodule.liftQ U proj hker
  let qEquiv : ((Fin 2 → k) ⧸ U) ≃ₗ[k] k :=
    LinearEquiv.ofBijective qHom
      ⟨by
        rw [injective_iff_map_eq_zero]; intro x hx
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact (Submodule.Quotient.mk_eq_zero _).mpr ((hmem v).mpr hx),
       fun r => ⟨Submodule.Quotient.mk (fun _ => r), rfl⟩⟩
  refine ⟨hmem, ⟨qEquiv, fun _ => rfl⟩, fun t1 t2 v => ?_⟩
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, borelDiag]

private lemma nontrivial_char_zero (k P : Type) [Field k] [Group P] (N : Subgroup P)
    (π : P →* (k →ₗ[k] k)) (hnt : ∃ n : N, π n.val 1 ≠ 1) :
    Subsingleton (Jacquet k N π) := by
  obtain ⟨n, hn⟩ := hnt
  have h1 : (1 : k) - π n.val 1 ∈ jacquetSub k N π := Submodule.subset_span ⟨1, n, rfl⟩
  have hne : (1 : k) - π n.val 1 ≠ 0 := sub_ne_zero.mpr hn.symm
  have htop : jacquetSub k N π = ⊤ := by
    rw [eq_top_iff]; intro r _
    simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne] using
      (jacquetSub k N π).smul_mem (r * ((1 : k) - π n.val 1)⁻¹) h1
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact (Submodule.Quotient.eq (jacquetSub k N π)).mpr (by rw [htop]; trivial)

end OMAMo356427Proof

theorem OMA.solution : type_of% @OMA.S_mo_356427.main :=
  ⟨fun k P V _ _ _ _ M N π hnorm => OMAMo356427Proof.descent_part k P V M N π hnorm,
   fun k P V _ _ _ _ N _ π hcard => OMAMo356427Proof.finite_exact_part k P V N π hcard,
   fun k _ U hU => OMAMo356427Proof.gl2_borel_part k U hU,
   fun k P _ _ N π hnt => OMAMo356427Proof.nontrivial_char_zero k P N π hnt⟩
