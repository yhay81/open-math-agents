import OMAStatements.S_mo_136829

namespace OMA.S_mo_136829_Proof

open OMA.S_mo_136829 Filter Topology Finset

private lemma rel_of_unit_eq {n : ℕ} {t t' : Fin (n + 1) → ℂ} {S : Finset (Fin (n + 1))}
    (hS : S.Nonempty) (ht : ∀ i, t i = 0 ↔ i ∈ S) (ht' : ∀ i, t' i = 0 ↔ i ∈ S) :
    rel (actBase (n := n)) t t' := by
  obtain ⟨j, hj⟩ := hS
  let r : Fin (n + 1) → ℂˣ := fun i =>
    if h : i ∈ S then 1
    else Units.mk0 (t' i / t i) (div_ne_zero (mt (ht' i).mp h) (mt (ht i).mp h))
  let σ : Fin (n + 1) → ℂˣ := fun i => if i = j then (∏ k, r k)⁻¹ else r i
  refine ⟨σ, ?_, ?_⟩
  · have hprod_r : ∏ k, r k = ∏ k ∈ univ.erase j, r k := by
      rw [← mul_prod_erase univ r (mem_univ j)]
      simp [r, hj]
    rw [← mul_prod_erase univ σ (mem_univ j)]
    have h1 : σ j = (∏ k, r k)⁻¹ := by simp [σ]
    have h2 : ∏ k ∈ univ.erase j, σ k = ∏ k ∈ univ.erase j, r k := by
      refine prod_congr rfl fun k hk => ?_
      simp [σ, ne_of_mem_erase hk]
    rw [h1, h2, ← hprod_r, inv_mul_cancel]
  · funext i
    change t' i = (σ i : ℂ) * t i
    by_cases hi : i ∈ S
    · rw [(ht i).mpr hi, (ht' i).mpr hi, mul_zero]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      have hσi : σ i = Units.mk0 (t' i / t i) (div_ne_zero (mt (ht' i).mp hi) (mt (ht i).mp hi)) := by
        simp [σ, r, hi, hij]
      rw [hσi]
      exact (div_mul_cancel₀ (t' i) (mt (ht i).mp hi)).symm

private lemma rel_actU_iff_rel_actBase {n : ℕ} {t t' : U n} :
    rel (actU (n := n)) t t' ↔ rel (actBase (n := n)) t.1 t'.1 := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, rfl⟩
  · rintro ⟨σ, hσ, h⟩
    exact ⟨σ, hσ, Subtype.ext h⟩

private lemma zero_set_eq_of_rel {n : ℕ} {t t' : Fin (n + 1) → ℂ}
    (h : rel (actBase (n := n)) t t') :
    univ.filter (fun i => t i = 0) = univ.filter (fun i => t' i = 0) := by
  rcases h with ⟨σ, _, rfl⟩
  ext i
  simp [actBase, Units.ne_zero]

private lemma rel_actU_symm {n : ℕ} {t t' : U n}
    (h : rel (actU (n := n)) t t') : rel (actU (n := n)) t' t := by
  rcases h with ⟨σ, hσ, rfl⟩
  refine ⟨σ⁻¹, ?_, ?_⟩
  · simp [hσ]
  · apply Subtype.ext
    funext i
    simp [actU, actBase]

private lemma part1 (n : ℕ) :
    ∀ (σ : Fin (n + 1) → ℂˣ) (t : U n), ∏ i, σ i = 1 → actU σ t = t → σ = 1 := by
  intro σ t hprod hact
  have hcoord : ∀ i, (σ i : ℂ) * t.1 i = t.1 i := fun i =>
    congrFun (congrArg Subtype.val hact) i
  have hne : ∀ i, t.1 i ≠ 0 → σ i = 1 := fun i hi => by
    apply Units.ext
    exact mul_right_cancel₀ hi (by simpa using hcoord i)
  funext j
  by_cases hj : t.1 j = 0
  · have hother : ∀ i ∈ univ.erase j, σ i = 1 := fun i hi =>
      hne i (fun h0 => (ne_of_mem_erase hi) (t.2 i j h0 hj))
    have : ∏ i, σ i = σ j := by
      rw [← mul_prod_erase univ σ (mem_univ j), prod_eq_one hother, mul_one]
    exact this.symm.trans hprod
  · exact hne j hj

private lemma part2 (n : ℕ) :
    ∃ q : Quot (rel (actU (n := n))) → ℂ, (∀ t : U n, q (Quot.mk _ t) = ∏ i, t.1 i) ∧
      Function.Surjective q ∧ IsLocalHomeomorph q ∧
      (∀ s ≠ 0, Nat.card (q ⁻¹' {s}) = 1) ∧ Nat.card (q ⁻¹' {0}) = n + 1 := by
  let q : Quot (rel (actU (n := n))) → ℂ := Quot.lift (fun t : U n => ∏ i, t.1 i) (by
    rintro t _ ⟨σ, hσ, rfl⟩
    change ∏ i, t.1 i = ∏ i, (σ i : ℂ) * t.1 i
    rw [prod_mul_distrib]
    have h1 : ∏ i, (σ i : ℂ) = 1 := by
      have := congrArg (fun u : ℂˣ => (u : ℂ)) hσ
      simpa using this
    rw [h1, one_mul])
  have hq_cont : Continuous q := by
    refine continuous_quot_lift _ ?_
    exact continuous_finsetProd _ fun i _ => (continuous_apply i).comp continuous_subtype_val
  let sec (j : Fin (n + 1)) (s : ℂ) : U n :=
    ⟨fun i => if i = j then s else 1, fun i k hi hk => by
      by_cases h1 : i = j <;> by_cases h2 : k = j
      · exact h1.trans h2.symm
      · simp [h2] at hk
      · simp [h1] at hi
      · simp [h1] at hi⟩
  have hsec_prod : ∀ j s, ∏ i, (sec j s).1 i = s := fun j s => by
    simp [sec, prod_ite_eq']
  have hsec_cont : ∀ j, Continuous (sec j) := fun j =>
    Continuous.subtype_mk (continuous_pi fun i => by
      by_cases hi : i = j
      · simpa [hi] using continuous_id'
      · simpa [hi] using continuous_const) _
  let V (j : Fin (n + 1)) : Set (U n) := {t | ∀ i ≠ j, t.1 i ≠ 0}
  let W (j : Fin (n + 1)) : Set (Quot (rel (actU (n := n)))) := Quot.mk _ '' V j
  let inv (j : Fin (n + 1)) : ℂ → Quot (rel (actU (n := n))) := fun s => Quot.mk _ (sec j s)
  have hV_open : ∀ j, IsOpen (V j) := fun j => by
    have : V j = ⋂ i ∈ univ.erase j, {t : U n | t.1 i ≠ 0} := by
      ext t
      simp [V]
    rw [this]
    refine isOpen_biInter_finset fun i _ => ?_
    exact isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
  have hinv_left : ∀ j (t : U n), t ∈ V j → inv j (q (Quot.mk _ t)) = Quot.mk _ t := by
    intro j t ht
    change Quot.mk _ (sec j (∏ i, t.1 i)) = Quot.mk _ t
    apply Quot.sound
    rw [rel_actU_iff_rel_actBase]
    let r : Fin (n + 1) → ℂˣ := fun i =>
      if h : i = j then 1 else Units.mk0 (t.1 i) (ht i h)
    let σ : Fin (n + 1) → ℂˣ := fun i => if i = j then (∏ k, r k)⁻¹ else r i
    refine ⟨σ, ?_, ?_⟩
    · have hprod_r : ∏ k, r k = ∏ k ∈ univ.erase j, r k := by
        rw [← mul_prod_erase univ r (mem_univ j)]
        simp [r]
      rw [← mul_prod_erase univ σ (mem_univ j)]
      have h1 : σ j = (∏ k, r k)⁻¹ := by simp [σ]
      have h2 : ∏ k ∈ univ.erase j, σ k = ∏ k ∈ univ.erase j, r k :=
        prod_congr rfl fun k hk => by simp [σ, ne_of_mem_erase hk]
      rw [h1, h2, ← hprod_r, inv_mul_cancel]
    · funext i
      change t.1 i = (σ i : ℂ) * (if i = j then ∏ k, t.1 k else 1)
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        have hprod_r : (∏ k, r k : ℂˣ) = ∏ k ∈ univ.erase i, r k := by
          rw [← mul_prod_erase univ r (mem_univ i)]
          simp [r]
        have hprod_t : ∏ k, t.1 k = t.1 i * ∏ k ∈ univ.erase i, t.1 k :=
          (mul_prod_erase univ t.1 (mem_univ i)).symm
        have hprod_eq : ((∏ k ∈ univ.erase i, r k : ℂˣ) : ℂ) = ∏ k ∈ univ.erase i, t.1 k := by
          change Units.coeHom ℂ (∏ k ∈ univ.erase i, r k) = ∏ k ∈ univ.erase i, t.1 k
          rw [map_prod]
          refine prod_congr rfl fun k hk => ?_
          simp [r, ne_of_mem_erase hk]
        have hne : (∏ k ∈ univ.erase i, t.1 k) ≠ 0 :=
          prod_ne_zero_iff.mpr fun k hk => ht k (ne_of_mem_erase hk)
        have hσi : (σ i : ℂ) = (∏ k ∈ univ.erase i, t.1 k)⁻¹ := by
          simp only [σ, ite_true, hprod_r, Units.val_inv_eq_inv_val, hprod_eq]
        rw [hσi, hprod_t, ← mul_assoc, mul_comm _ (t.1 i), mul_assoc, inv_mul_cancel₀ hne, mul_one]
      · simp [hij, σ, r]
  refine ⟨q, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro s
    exact ⟨inv 0 s, hsec_prod 0 s⟩
  · -- IsLocalHomeomorph q
    have hV_inv : ∀ j (a b : U n), rel (actU (n := n)) a b → (a ∈ V j ↔ b ∈ V j) := by
      intro j a b h
      have hz := zero_set_eq_of_rel (rel_actU_iff_rel_actBase.mp h)
      have heq : ∀ i, a.1 i = 0 ↔ b.1 i = 0 := fun i => by
        have := congrArg (fun S => i ∈ S) hz
        simpa using this
      exact forall₂_congr fun i _ => not_congr (heq i)
    have hpre_W' : ∀ j, Quot.mk (rel (actU (n := n))) ⁻¹' W j = V j := fun j => by
      ext t
      constructor
      · rintro ⟨t', ht', heq⟩
        have hgen : ∀ a b : U n, Relation.EqvGen (rel (actU (n := n))) a b → (a ∈ V j ↔ b ∈ V j) := by
          intro a b hab
          induction hab with
          | rel x y h => exact hV_inv j x y h
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact (hgen t' t (Quot.eq.mp heq)).mp ht'
      · intro ht
        exact ⟨t, ht, rfl⟩
    have hW_open : ∀ j, IsOpen (W j) := fun j => by
      rw [isOpen_coinduced, hpre_W' j]
      exact hV_open j
    intro x
    obtain ⟨t, rfl⟩ := Quot.exists_rep x
    have hj_ex : ∃ j : Fin (n + 1), t ∈ V j := by
      by_cases h0 : ∃ j : Fin (n + 1), t.1 j = 0
      · obtain ⟨j, hj⟩ := h0
        exact ⟨j, fun i hi h0i => hi (t.2 i j h0i hj)⟩
      · push Not at h0
        exact ⟨0, fun i _ => h0 i⟩
    obtain ⟨j, htV⟩ := hj_ex
    let e : OpenPartialHomeomorph (Quot (rel (actU (n := n)))) ℂ :=
      { toFun := q
        invFun := inv j
        source := W j
        target := Set.univ
        map_source' := fun _ _ => Set.mem_univ _
        map_target' := fun s _ => ⟨sec j s, fun i hi => by simp [sec, hi], rfl⟩
        left_inv' := fun y hy => by
          rcases hy with ⟨u, hu, rfl⟩
          exact hinv_left j u hu
        right_inv' := fun s _ => hsec_prod j s
        open_source := hW_open j
        open_target := isOpen_univ
        continuousOn_toFun := hq_cont.continuousOn
        continuousOn_invFun := (continuous_quot_mk.comp (hsec_cont j)).continuousOn }
    exact ⟨e, ⟨t, htV, rfl⟩, rfl⟩
  · -- fiber over s ≠ 0 has card 1
    intro s hs
    have hs_mem : inv 0 s ∈ q ⁻¹' {s} := by
      change q (Quot.mk _ (sec 0 s)) = s
      exact hsec_prod 0 s
    have huniq : ∀ y : q ⁻¹' {s}, y = ⟨inv 0 s, hs_mem⟩ := by
      rintro ⟨y, hy⟩
      apply Subtype.ext
      obtain ⟨t, rfl⟩ := Quot.exists_rep y
      have hprod : ∏ i, t.1 i = s := hy
      have htV : t ∈ V 0 := fun i _ h0 => hs (by rw [← hprod]; exact prod_eq_zero (mem_univ i) h0)
      dsimp only
      rw [← hinv_left 0 t htV]
      change inv 0 (∏ i, t.1 i) = inv 0 s
      rw [hprod]
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => (huniq a).trans (huniq b).symm⟩, ⟨⟨inv 0 s, hs_mem⟩⟩⟩
  · -- fiber over 0 has card n + 1
    let zeroSet : Quot (rel (actU (n := n))) → Finset (Fin (n + 1)) :=
      Quot.lift (fun t => univ.filter (fun i => t.1 i = 0))
        (fun a b h => zero_set_eq_of_rel (rel_actU_iff_rel_actBase.mp h))
    let f : q ⁻¹' {0} → Fin (n + 1) := fun y =>
      Classical.choose (show ∃ j : Fin (n + 1), j ∈ zeroSet y.1 by
        rcases y with ⟨y, hy⟩
        obtain ⟨t, rfl⟩ := Quot.exists_rep y
        obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp hy
        exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩)
    let g : Fin (n + 1) → q ⁻¹' {0} := fun j => ⟨inv j 0, hsec_prod j 0⟩
    have hf_spec : ∀ y : q ⁻¹' {0}, f y ∈ zeroSet y.1 := fun y =>
      Classical.choose_spec (show ∃ j : Fin (n + 1), j ∈ zeroSet y.1 by
        rcases y with ⟨y, hy⟩
        obtain ⟨t, rfl⟩ := Quot.exists_rep y
        obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp hy
        exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩)
    have hfg : Function.LeftInverse f g := by
      intro j
      have hmem := hf_spec (g j)
      have hz : zeroSet (g j).1 = {j} := by
        ext i
        simp [zeroSet, g, inv, sec]
      rw [hz, mem_singleton] at hmem
      exact hmem
    have hgf : Function.RightInverse f g := by
      rintro ⟨y, hy⟩
      apply Subtype.ext
      obtain ⟨t, rfl⟩ := Quot.exists_rep y
      have hmem : t.1 (f ⟨Quot.mk _ t, hy⟩) = 0 := by
        have := hf_spec ⟨Quot.mk _ t, hy⟩
        simpa [zeroSet] using this
      have htV : t ∈ V (f ⟨Quot.mk _ t, hy⟩) := fun i hi h0 => hi (t.2 i _ h0 hmem)
      change inv (f ⟨Quot.mk _ t, hy⟩) 0 = Quot.mk _ t
      have h0 : q (Quot.mk _ t) = 0 := hy
      exact (congrArg (inv (f ⟨Quot.mk _ t, hy⟩)) h0.symm).trans
        (hinv_left (f ⟨Quot.mk _ t, hy⟩) t htV)
    have e : q ⁻¹' {0} ≃ Fin (n + 1) := ⟨f, g, hgf, hfg⟩
    rw [Nat.card_congr e, Nat.card_fin]

private lemma part3 (n : ℕ) :
    Nat.card {z : Quot (rel (actBase (n := n))) // ∃ t, z = Quot.mk _ t ∧ ∏ i, t i = 0} =
      2 ^ (n + 1) - 1 := by
  let zeroSet : Quot (rel (actBase (n := n))) → Finset (Fin (n + 1)) :=
    Quot.lift (fun t => univ.filter (fun i => t i = 0)) (fun _ _ h => zero_set_eq_of_rel h)
  let f : {z : Quot (rel (actBase (n := n))) // ∃ t, z = Quot.mk _ t ∧ ∏ i, t i = 0} →
      {S : Finset (Fin (n + 1)) // S.Nonempty} := fun z =>
    ⟨zeroSet z.1, by
      rcases z.2 with ⟨t, ht, hprod⟩
      obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp hprod
      exact ⟨j, by rw [ht]; exact mem_filter.mpr ⟨mem_univ j, hj⟩⟩⟩
  let g : {S : Finset (Fin (n + 1)) // S.Nonempty} →
      {z : Quot (rel (actBase (n := n))) // ∃ t, z = Quot.mk _ t ∧ ∏ i, t i = 0} := fun S =>
    ⟨Quot.mk _ (fun i => if i ∈ S.1 then 0 else 1), by
      refine ⟨fun i => if i ∈ S.1 then 0 else 1, rfl, ?_⟩
      obtain ⟨j, hj⟩ := S.2
      exact prod_eq_zero (mem_univ j) (if_pos hj)⟩
  have hfg : Function.LeftInverse g f := by
    rintro ⟨z, t, rfl, hprod⟩
    apply Subtype.ext
    change Quot.mk _ (fun i => if i ∈ univ.filter (fun j => t j = 0) then 0 else 1) = Quot.mk _ t
    apply Quot.sound
    have hne : (univ.filter (fun j => t j = 0)).Nonempty := by
      obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp hprod
      exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    exact rel_of_unit_eq hne
      (fun i => by simp)
      (fun i => by simp)
  have hgf : Function.RightInverse g f := by
    rintro ⟨S, hS⟩
    apply Subtype.ext
    ext i
    simp [f, g, zeroSet]
  let e := Equiv.mk f g hfg hgf
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have : Fintype.card {S : Finset (Fin (n + 1)) // S.Nonempty} =
      (univ.erase (∅ : Finset (Fin (n + 1)))).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]

private lemma part4 (n : ℕ) (hn : 1 ≤ n)
    (M : Type) [TopologicalSpace M] (act : (Fin (n + 1) → ℂˣ) → M → M)
    (p : M → (Fin (n + 1) → ℂ)) (s : U n → M) (_hp : Continuous p) (hs : Continuous s)
    (hp_eq : ∀ σ m, ∏ i, σ i = 1 → p (act σ m) = actBase σ (p m))
    (hs_eq : ∀ σ t, ∏ i, σ i = 1 → s (actU σ t) = act σ (s t))
    (hsec : ∀ t, p (s t) = t.1)
    (q : Quot (rel act) → ℂ) (hq : ∀ m, q (Quot.mk _ m) = ∏ i, p m i) :
    ¬ IsSeparatedMap q := by
  intro hsep
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let e0 : U n := ⟨fun i => if i = i0 then 0 else 1, fun i j hi hj => by
    by_cases h1 : i = i0 <;> by_cases h2 : j = i0
    · exact h1.trans h2.symm
    · simp [h2] at hj
    · simp [h1] at hi
    · simp [h1] at hi⟩
  let e1 : U n := ⟨fun i => if i = i1 then 0 else 1, fun i j hi hj => by
    by_cases h1 : i = i1 <;> by_cases h2 : j = i1
    · exact h1.trans h2.symm
    · simp [h2] at hj
    · simp [h1] at hi
    · simp [h1] at hi⟩
  have hq0 : q (Quot.mk _ (s e0)) = 0 := by
    rw [hq, hsec]
    exact prod_eq_zero (mem_univ i0) (by simp [e0])
  have hq1 : q (Quot.mk _ (s e1)) = 0 := by
    rw [hq, hsec]
    exact prod_eq_zero (mem_univ i1) (by simp [e1])
  let zeroSetM : Quot (rel act) → Finset (Fin (n + 1)) :=
    Quot.lift (fun m => univ.filter (fun i => p m i = 0)) (by
      rintro m _ ⟨σ, hσ, rfl⟩
      rw [hp_eq σ m hσ]
      exact zero_set_eq_of_rel ⟨σ, hσ, rfl⟩)
  have hne : Quot.mk (rel act) (s e0) ≠ Quot.mk (rel act) (s e1) := by
    intro heq
    have := congrArg (fun x => i0 ∈ zeroSetM x) heq
    simp [zeroSetM, hsec, e0, e1, hi01] at this
  obtain ⟨u, v, hu, hv, h0u, h1v, hdisj⟩ := hsep _ _ (hq0.trans hq1.symm) hne
  let c : ℕ → ℂ := fun k => ((k + 1 : ℕ) : ℂ)⁻¹
  have hc_ne : ∀ k, c k ≠ 0 := fun k => inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  let uSeq : ℕ → U n := fun k =>
    ⟨fun i => if i = i0 then c k else 1, fun i j hi _ => by
      exfalso
      by_cases h1 : i = i0
      · simp [h1, hc_ne k] at hi
      · simp [h1] at hi⟩
  let vSeq : ℕ → U n := fun k =>
    ⟨fun i => if i = i1 then c k else 1, fun i j hi _ => by
      exfalso
      by_cases h1 : i = i1
      · simp [h1, hc_ne k] at hi
      · simp [h1] at hi⟩
  have hc_tend : Tendsto c atTop (nhds 0) := by
    have hr : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hc' : Tendsto (Complex.ofReal ∘ fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop
        (nhds (Complex.ofReal 0)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    simpa [c, Function.comp_def] using hc'
  have hu_tend : Tendsto uSeq atTop (nhds e0) := by
    refine tendsto_subtype_rng.mpr ?_
    refine tendsto_pi_nhds.mpr fun i => ?_
    by_cases hi : i = i0
    · simp [uSeq, e0, hi, hc_tend]
    · simp [uSeq, e0, hi, tendsto_const_nhds]
  have hv_tend : Tendsto vSeq atTop (nhds e1) := by
    refine tendsto_subtype_rng.mpr ?_
    refine tendsto_pi_nhds.mpr fun i => ?_
    by_cases hi : i = i1
    · simp [vSeq, e1, hi, hc_tend]
    · simp [vSeq, e1, hi, tendsto_const_nhds]
  have hcont : Continuous (fun t : U n => Quot.mk (rel act) (s t)) := continuous_quot_mk.comp hs
  have hev_u : ∀ᶠ k in atTop, Quot.mk (rel act) (s (uSeq k)) ∈ u :=
    (hcont.continuousAt.tendsto.comp hu_tend).eventually (hu.mem_nhds h0u)
  have hev_v : ∀ᶠ k in atTop, Quot.mk (rel act) (s (vSeq k)) ∈ v :=
    (hcont.continuousAt.tendsto.comp hv_tend).eventually (hv.mem_nhds h1v)
  obtain ⟨k, hku, hkv⟩ := (hev_u.and hev_v).exists
  let a : ℂˣ := Units.mk0 (c k) (hc_ne k)
  let σ : Fin (n + 1) → ℂˣ := fun i => if i = i0 then a⁻¹ else if i = i1 then a else 1
  have hσ_prod : ∏ i, σ i = 1 := by
    rw [← mul_prod_erase univ σ (mem_univ i0)]
    have hi1_mem : i1 ∈ univ.erase i0 := mem_erase.mpr ⟨hi01.symm, mem_univ i1⟩
    rw [← mul_prod_erase (univ.erase i0) σ hi1_mem]
    have hrest : ∏ i ∈ (univ.erase i0).erase i1, σ i = 1 :=
      prod_eq_one fun i hi => by
        have h1 : i ≠ i1 := ne_of_mem_erase hi
        have h0 : i ≠ i0 := ne_of_mem_erase (mem_of_mem_erase hi)
        simp [σ, h0, h1]
    simp [σ, hi01.symm, hrest]
  have hact_uv : actU σ (uSeq k) = vSeq k := by
    apply Subtype.ext
    funext i
    change (σ i : ℂ) * (if i = i0 then c k else 1) = if i = i1 then c k else 1
    by_cases h0 : i = i0
    · subst h0
      simp [σ, hi01, a, hc_ne k]
    · by_cases h1 : i = i1
      · subst h1
        simp [σ, h0, a]
      · simp [σ, h0, h1]
  have hq_eq : Quot.mk (rel act) (s (uSeq k)) = Quot.mk (rel act) (s (vSeq k)) := by
    apply Quot.sound
    refine ⟨σ, hσ_prod, ?_⟩
    rw [← hs_eq σ (uSeq k) hσ_prod, hact_uv]
  rw [hq_eq] at hku
  exact Set.disjoint_left.mp hdisj hku hkv

end OMA.S_mo_136829_Proof

theorem OMA.solution : type_of% @OMA.S_mo_136829.main := by
  intro n
  exact ⟨OMA.S_mo_136829_Proof.part1 n, OMA.S_mo_136829_Proof.part2 n,
    OMA.S_mo_136829_Proof.part3 n, OMA.S_mo_136829_Proof.part4 n⟩
