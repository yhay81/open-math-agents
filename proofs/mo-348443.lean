import OMAStatements.S_mo_348443
import Mathlib

namespace MO348443

open OMA.S_mo_348443

private def CommTuple (d : ℕ) (G : Type) [Group G] : Type :=
  {t : Fin d → G // ∀ i j, Commute (t i) (t j)}

private def prodList {d : ℕ} {G : Type} [Group G] (t : Fin d → G) (e : Fin d → ℤ) : List (Fin d) → G
  | [] => 1
  | i :: l => t i ^ e i * prodList t e l

private lemma commute_prodList_right {d : ℕ} {G : Type} [Group G] (t : Fin d → G)
    (e : Fin d → ℤ) (a : G) (ha : ∀ i, Commute a (t i)) :
    ∀ l : List (Fin d), Commute a (prodList t e l)
  | [] => Commute.one_right a
  | i :: l => ((ha i).zpow_right (e i)).mul_right (commute_prodList_right t e a ha l)

private lemma prodList_mul {d : ℕ} {G : Type} [Group G] (t : Fin d → G)
    (ht : ∀ i j, Commute (t i) (t j)) (a b : Fin d → ℤ) :
    ∀ l : List (Fin d), prodList t a l * prodList t b l = prodList t (fun i => a i + b i) l
  | [] => mul_one 1
  | i :: l => by
    dsimp [prodList]
    have hcomm : Commute (prodList t a l) (t i ^ b i) :=
      ((commute_prodList_right t a (t i) (fun j => ht i j) l).zpow_left (b i)).symm
    calc (t i ^ a i * prodList t a l) * (t i ^ b i * prodList t b l)
        = t i ^ a i * (prodList t a l * t i ^ b i) * prodList t b l := by group
      _ = t i ^ a i * (t i ^ b i * prodList t a l) * prodList t b l := by rw [hcomm.eq]
      _ = (t i ^ a i * t i ^ b i) * (prodList t a l * prodList t b l) := by group
      _ = t i ^ (a i + b i) * prodList t (fun i => a i + b i) l := by
        rw [← zpow_add, prodList_mul t ht a b l]

private lemma prodList_one {d : ℕ} {G : Type} [Group G] (t : Fin d → G) :
    ∀ l : List (Fin d), prodList t (fun _ => 0) l = 1
  | [] => rfl
  | i :: l => by dsimp [prodList]; rw [zpow_zero, one_mul, prodList_one t l]

private lemma prodList_map_hom {d : ℕ} {G H : Type} [Group G] [Group H]
    (f : H →* G) (u : Fin d → H) (e : Fin d → ℤ) :
    ∀ l : List (Fin d), prodList (fun i => f (u i)) e l = f (prodList u e l)
  | [] => (map_one f).symm
  | i :: l => by dsimp [prodList]; rw [map_mul, map_zpow, prodList_map_hom f u e l]

private lemma prodList_mulSingle {d : ℕ} {G : Type} [Group G] (t : Fin d → G) (j : Fin d) :
    ∀ l : List (Fin d), j ∉ l → prodList t (fun i => if i = j then 1 else 0) l = 1
  | [], _ => rfl
  | i :: l, h => by
    have hij : i ≠ j := fun heq => h (heq ▸ List.mem_cons_self)
    have hjl : j ∉ l := fun hm => h (List.mem_cons_of_mem _ hm)
    dsimp [prodList]
    rw [if_neg hij, zpow_zero, one_mul, prodList_mulSingle t j l hjl]

private lemma prodList_mulSingle_mem {d : ℕ} {G : Type} [Group G] (t : Fin d → G) (j : Fin d) :
    ∀ l : List (Fin d), l.Nodup → j ∈ l → prodList t (fun i => if i = j then 1 else 0) l = t j
  | [], _, h => by simp at h
  | i :: l, hnd, hm => by
    rw [List.nodup_cons] at hnd
    dsimp [prodList]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, zpow_one, prodList_mulSingle t i l hnd.1, mul_one]
    · have hjl : j ∈ l := (List.mem_cons.mp hm).resolve_left (Ne.symm hij)
      rw [if_neg hij, zpow_zero, one_mul, prodList_mulSingle_mem t j l hnd.2 hjl]

private lemma prodList_basis_eq {d : ℕ} (v : Fin d → Multiplicative ℤ) (k : Fin d) :
    ∀ l : List (Fin d), l.Nodup →
      prodList (fun i : Fin d => (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)) : Fin d → Multiplicative ℤ))
        (fun i => Multiplicative.toAdd (v i)) l k = if k ∈ l then v k else 1
  | [], _ => by simp [prodList]
  | i :: l, hnd => by
    rw [List.nodup_cons] at hnd
    have h0 : (prodList (fun i : Fin d => (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)) : Fin d → Multiplicative ℤ))
        (fun i => Multiplicative.toAdd (v i)) (i :: l)) k =
      ((Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)) : Fin d → Multiplicative ℤ) k) ^ Multiplicative.toAdd (v i) *
      (prodList (fun i : Fin d => (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)) : Fin d → Multiplicative ℤ))
        (fun i => Multiplicative.toAdd (v i)) l) k := by
      simp only [prodList, Pi.mul_apply, Pi.pow_apply]
    rw [h0, prodList_basis_eq v k l hnd.2]
    by_cases hki : k = i
    · subst hki
      simp [hnd.1, Pi.mulSingle_eq_same, ← ofAdd_zsmul]
    · simp [hki, Pi.mulSingle_eq_of_ne hki]

private def flatEquivCommTuple (d : ℕ) (G : Type) [Group G] :
    Flat d G ≃ CommTuple d G where
  toFun f := ⟨fun i => f (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ))), fun i j => by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
    congr 1; funext k; exact mul_comm _ _⟩
  invFun t :=
    { toFun := fun v => prodList t.1 (fun i => Multiplicative.toAdd (v i)) (List.finRange d)
      map_one' := prodList_one t.1 (List.finRange d)
      map_mul' := fun u v => by
        have h := prodList_mul t.1 t.2 (fun i => Multiplicative.toAdd (u i))
          (fun i => Multiplicative.toAdd (v i)) (List.finRange d)
        simpa [toAdd_mul] using h.symm }
  left_inv f := by
    ext v
    dsimp only
    change prodList (fun i => f (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ))))
      (fun i => Multiplicative.toAdd (v i)) (List.finRange d) = f v
    rw [prodList_map_hom]
    congr 1; funext k
    rw [prodList_basis_eq v k (List.finRange d) (List.nodup_finRange d),
      if_pos (List.mem_finRange k)]
  right_inv t := by
    apply Subtype.ext; funext j
    dsimp only
    change prodList t.1 (fun i => Multiplicative.toAdd
      ((Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ)) : Fin d → Multiplicative ℤ) i)) (List.finRange d) = t.1 j
    have heq : (fun i => Multiplicative.toAdd
        ((Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ)) : Fin d → Multiplicative ℤ) i)) =
        (fun i => if i = j then (1 : ℤ) else 0) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [Pi.mulSingle_eq_same]
      · simp [hij]
    rw [heq]
    exact prodList_mulSingle_mem t.1 j (List.finRange d) (List.nodup_finRange d) (List.mem_finRange j)

private def conjAction (p n : ℕ) (G : Type) [Group G] : MulAction G (PTuple p n G) where
  smul g t := ⟨fun i => g * t.1 i * g⁻¹,
    ⟨fun i j => by
      rw [Commute, SemiconjBy]
      have h := (t.2.1 i j).eq
      calc g * t.1 i * g⁻¹ * (g * t.1 j * g⁻¹)
          = g * (t.1 i * t.1 j) * g⁻¹ := by group
        _ = g * (t.1 j * t.1 i) * g⁻¹ := by rw [h]
        _ = g * t.1 j * g⁻¹ * (g * t.1 i * g⁻¹) := by group,
     fun i => by
      obtain ⟨k, hk⟩ := t.2.2 i
      refine ⟨k, ?_⟩
      have hconj : ∀ m : ℕ, (g * t.1 i * g⁻¹) ^ m = g * t.1 i ^ m * g⁻¹ := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, ih]; group
      rw [hconj, hk]; group⟩⟩
  one_smul t := Subtype.ext (funext fun i => by change (1 : G) * t.1 i * 1⁻¹ = t.1 i; group)
  mul_smul g h t := Subtype.ext (funext fun i => by
    change (g * h) * t.1 i * (g * h)⁻¹ = g * (h * t.1 i * h⁻¹) * g⁻¹; group)

private lemma chi_mul_card_eq (p n : ℕ) (G : Type) [Group G] [Finite G] :
    chi p n G * Nat.card G =
      Nat.card {x : G × PTuple p n G // ∀ i, Commute x.1 (x.2.1 i)} := by
  classical
  letI := Fintype.ofFinite G
  letI : Fintype (PTuple p n G) := Fintype.ofFinite _
  letI : MulAction G (PTuple p n G) := conjAction p n G
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (PTuple p n G)
  have horb : Nat.card (MulAction.orbitRel.Quotient G (PTuple p n G)) = chi p n G := by
    unfold chi
    refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun s t => ?_)
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹, fun i => ?_⟩
      have h := congrFun (congrArg Subtype.val hg) i
      change g * t.1 i * g⁻¹ = s.1 i at h
      dsimp; rw [← h]; group
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹, Subtype.ext (funext fun i => ?_)⟩
      have h := hg i; dsimp at h
      change g⁻¹ * t.1 i * (g⁻¹)⁻¹ = s.1 i
      rw [h]; group
  have hcard_lhs : (∑ g : G, Fintype.card (MulAction.fixedBy (PTuple p n G) g)) =
      Nat.card {x : G × PTuple p n G // ∀ i, Commute x.1 (x.2.1 i)} := by
    rw [Nat.card_eq_fintype_card]
    let e : (Σ g : G, MulAction.fixedBy (PTuple p n G) g) ≃
        {x : G × PTuple p n G // ∀ i, Commute x.1 (x.2.1 i)} :=
      { toFun := fun ⟨g, t, ht⟩ => ⟨(g, t), fun i => by
          have h := congrFun (congrArg Subtype.val ht) i
          change g * t.1 i * g⁻¹ = t.1 i at h
          rw [Commute, SemiconjBy]
          calc g * t.1 i = (g * t.1 i * g⁻¹) * g := by group
            _ = t.1 i * g := by rw [h]⟩
        invFun := fun ⟨⟨g, t⟩, hc⟩ => ⟨g, t, Subtype.ext (funext fun i => by
          change g * t.1 i * g⁻¹ = t.1 i
          rw [(hc i).eq]; group)⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [← Fintype.card_congr e, Fintype.card_sigma]
  rw [← hcard_lhs, hburn, ← horb, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

private lemma main_proof : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (n : ℕ),
    (IsPGroup p G → (chi p n G : ℚ) = Z (n + 1) G ∧ Module.finrank ℂ (States n G) = chi p n G) ∧
    ((chi p (n + 1) G : ℚ) = ∑ᶠ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1},
      ((Nat.card (Subgroup.centralizer ({g.1} : Set G)) : ℚ) / Nat.card G) *
        chi p n (Subgroup.centralizer ({g.1} : Set G))) ∧
    (IsPGroup p G → (∀ a b : G, a * b = b * a) → chi p n G = Nat.card G ^ n) ∧
    chi p 0 G = 1 := by
  intro p _ G _ _ n
  classical
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have hG_ne : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
  have hp1 : IsPGroup p G → (chi p n G : ℚ) = Z (n + 1) G ∧ Module.finrank ℂ (States n G) = chi p n G := by
    intro hP
    constructor
    · unfold Z
      rw [eq_div_iff hG_ne]
      norm_cast
      rw [chi_mul_card_eq p n G]
      refine Nat.card_congr (Equiv.trans ?_ (flatEquivCommTuple (n + 1) G).symm)
      exact
        { toFun := fun ⟨⟨g, t⟩, hc⟩ => ⟨Fin.cons g t.1, fun i j => by
            refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
            · exact Commute.refl g
            · intro j'; exact hc j'
            · intro i'; exact (hc i').symm
            · intro i' j'; exact t.2.1 j' i'⟩
          invFun := fun ⟨u, hu⟩ => ⟨(u 0, ⟨fun i => u i.succ,
            ⟨fun i j => hu i.succ j.succ, fun i => hP _⟩⟩),
            fun i => hu 0 i.succ⟩
          left_inv := fun ⟨⟨g, ⟨t, _⟩⟩, _⟩ => by
            apply Subtype.ext; apply Prod.ext
            · simp
            · apply Subtype.ext; funext i; simp
          right_inv := fun ⟨u, _⟩ => by
            apply Subtype.ext; funext i
            refine Fin.cases ?_ ?_ i <;> simp }
    · letI : Fintype (Quotient (conjSetoid p n G)) := Fintype.ofFinite _
      let eFlat : Flat n G ≃ PTuple p n G :=
        (flatEquivCommTuple n G).trans
          { toFun := fun ⟨t, ht⟩ => ⟨t, ⟨ht, fun i => hP (t i)⟩⟩
            invFun := fun ⟨t, ht, _⟩ => ⟨t, ht⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
      have heFlat_conj : ∀ (g : G) (f : Flat n G),
          (eFlat ((MulAut.conj g).toMonoidHom.comp f)).1 = fun i => g * (eFlat f).1 i * g⁻¹ := by
        intro g f; funext i
        change MulAut.conj g (f (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)))) =
          g * f (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ))) * g⁻¹
        rfl
      let eLin : States n G ≃ₗ[ℂ] (Quotient (conjSetoid p n G) → ℂ) :=
        { toFun := fun ψ => Quotient.lift (fun t => ψ.1 (eFlat.symm t)) (by
            rintro s t ⟨g, hg⟩
            have hconj : eFlat.symm t = (MulAut.conj g).toMonoidHom.comp (eFlat.symm s) := by
              apply eFlat.injective
              apply Subtype.ext
              rw [Equiv.apply_symm_apply, heFlat_conj, Equiv.apply_symm_apply]
              funext i; exact hg i
            rw [hconj, ψ.2 g (eFlat.symm s)])
          map_add' := fun _ _ => funext (Quotient.ind fun _ => rfl)
          map_smul' := fun _ _ => funext (Quotient.ind fun _ => rfl)
          invFun := fun φ => ⟨fun f => φ (Quotient.mk (conjSetoid p n G) (eFlat f)), by
            intro g f; dsimp only; congr 1; apply Quotient.sound
            refine ⟨g⁻¹, fun i => ?_⟩
            rw [congrFun (heFlat_conj g f) i]; group⟩
          left_inv := fun ψ => by ext f; dsimp; simp
          right_inv := fun φ => funext (Quotient.ind fun t => by dsimp; simp) }
      rw [eLin.finrank_eq, Module.finrank_pi, chi, Nat.card_eq_fintype_card]
  have hp2 : (chi p (n + 1) G : ℚ) = ∑ᶠ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1},
      ((Nat.card (Subgroup.centralizer ({g.1} : Set G)) : ℚ) / Nat.card G) *
        chi p n (Subgroup.centralizer ({g.1} : Set G)) := by
    letI := Fintype.ofFinite G
    rw [finsum_eq_sum_of_fintype]
    suffices h : (chi p (n + 1) G : ℚ) * Nat.card G =
        ∑ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1},
          (chi p n (Subgroup.centralizer ({g.1} : Set G)) : ℚ) *
            Nat.card (Subgroup.centralizer ({g.1} : Set G)) by
      rw [show ∑ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1},
          ((Nat.card (Subgroup.centralizer ({g.1} : Set G)) : ℚ) / Nat.card G) *
            chi p n (Subgroup.centralizer ({g.1} : Set G)) =
          (∑ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1},
            (chi p n (Subgroup.centralizer ({g.1} : Set G)) : ℚ) *
              Nat.card (Subgroup.centralizer ({g.1} : Set G))) / Nat.card G by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun g _ => by ring]
      rw [eq_div_iff hG_ne]
      exact h
    norm_cast
    rw [chi_mul_card_eq p (n + 1) G]
    have hsum_eq : ∑ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1},
        chi p n (Subgroup.centralizer ({g.1} : Set G)) *
          Nat.card (Subgroup.centralizer ({g.1} : Set G)) =
        ∑ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1},
          Nat.card {x : Subgroup.centralizer ({g.1} : Set G) ×
            PTuple p n (Subgroup.centralizer ({g.1} : Set G)) // ∀ i, Commute x.1 (x.2.1 i)} :=
      Finset.sum_congr rfl fun g _ => chi_mul_card_eq p n _
    rw [hsum_eq]
    have hsig : (∑ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1},
        Nat.card {x : Subgroup.centralizer ({g.1} : Set G) ×
          PTuple p n (Subgroup.centralizer ({g.1} : Set G)) // ∀ i, Commute x.1 (x.2.1 i)}) =
        Nat.card (Σ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1},
          {x : Subgroup.centralizer ({g.1} : Set G) ×
            PTuple p n (Subgroup.centralizer ({g.1} : Set G)) // ∀ i, Commute x.1 (x.2.1 i)}) := by
      simp_rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_sigma).symm
    rw [hsig]
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨⟨h, t⟩, hc⟩ =>
          ⟨⟨t.1 0, t.2.2 0⟩,
           ⟨(⟨h, Subgroup.mem_centralizer_singleton_iff.mpr (hc 0).eq⟩,
             ⟨fun i => ⟨t.1 i.succ, Subgroup.mem_centralizer_singleton_iff.mpr (t.2.1 0 i.succ).eq.symm⟩,
              ⟨fun i j => Subtype.ext (t.2.1 i.succ j.succ).eq,
               fun i => by obtain ⟨k, hk⟩ := t.2.2 i.succ; exact ⟨k, Subtype.ext hk⟩⟩⟩),
            fun i => Subtype.ext (hc i.succ).eq⟩⟩
        invFun := fun ⟨g, ⟨⟨h, t⟩, hc⟩⟩ =>
          ⟨(h.1, ⟨Fin.cons g.1 (fun i => (t.1 i).1),
            ⟨fun i j => by
              refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
              · exact Commute.refl g.1
              · intro j'; exact (Subgroup.mem_centralizer_singleton_iff.mp (t.1 j').2).symm
              · intro i'; exact Subgroup.mem_centralizer_singleton_iff.mp (t.1 i').2
              · intro i' j'; exact congrArg Subtype.val (t.2.1 j' i'),
             fun i => by
              refine Fin.cases ?_ ?_ i
              · exact g.2
              · intro i'; obtain ⟨k, hk⟩ := t.2.2 i'; exact ⟨k, congrArg Subtype.val hk⟩⟩⟩),
           fun i => by
            refine Fin.cases ?_ ?_ i
            · exact Subgroup.mem_centralizer_singleton_iff.mp h.2
            · intro i'; exact congrArg Subtype.val (hc i')⟩
        left_inv := fun ⟨⟨h, ⟨t, _⟩⟩, _⟩ => by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · apply Subtype.ext; funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨g, ⟨⟨h, ⟨t, _⟩⟩, _⟩⟩ => by
          apply Sigma.ext rfl; simp only [heq_eq_eq] }
  have hp3 : IsPGroup p G → (∀ a b : G, a * b = b * a) → chi p n G = Nat.card G ^ n := by
    intro hP hcomm
    letI := Fintype.ofFinite G
    unfold chi
    have e1 : Quotient (conjSetoid p n G) ≃ (Fin n → G) :=
      { toFun := Quotient.lift (fun t => t.1) (by
          rintro s t ⟨g, hg⟩; funext i
          rw [hg i, hcomm g (s.1 i)]; group)
        invFun := fun f => Quotient.mk _ ⟨f, ⟨fun i j => hcomm _ _, fun i => hP _⟩⟩
        left_inv := Quotient.ind fun t => Quotient.sound ⟨1, fun i => by simp⟩
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      ← Nat.card_eq_fintype_card]
  have hp4 : chi p 0 G = 1 := by
    unfold chi
    haveI : Unique (Quotient (conjSetoid p 0 G)) :=
      { default := Quotient.mk _ ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
        uniq := Quotient.ind fun t => Quotient.sound ⟨1, fun i => i.elim0⟩ }
    exact Nat.card_unique
  exact ⟨hp1, hp2, hp3, hp4⟩

end MO348443

theorem OMA.solution : type_of% @OMA.S_mo_348443.main := MO348443.main_proof
