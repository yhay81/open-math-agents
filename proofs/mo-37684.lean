import OMAStatements.S_mo_37684
import Mathlib

open OMA.S_mo_37684

namespace OMAMo37684Proof

private lemma strictMono_fin_eq {α : Type} [LinearOrder α] {k : ℕ} {f g : Fin k → α}
    (hf : StrictMono f) (hg : StrictMono g) (hr : ∀ x, (∃ i, f i = x) ↔ (∃ j, g j = x)) :
    ∀ i : Fin k, f i = g i := by
  have hle : ∀ {f' g' : Fin k → α}, StrictMono f' → StrictMono g' →
      (∀ x, (∃ i, f' i = x) ↔ (∃ j, g' j = x)) → ∀ i : Fin k, f' i ≤ g' i := by
    intro f' g' hf' hg' hr' i
    obtain ⟨j, hj⟩ := (hr' (g' i)).mpr ⟨i, rfl⟩
    by_contra hlt
    have hgf : g' i < f' i := lt_of_not_ge hlt
    have hinj : (Finset.univ.filter fun s : Fin k => s.val ≤ i.val).card ≤
        (Finset.univ.filter fun r : Fin k => r.val < i.val).card := by
      let φ : Fin k → Fin k := fun s => Classical.choose ((hr' (g' s)).mpr ⟨s, rfl⟩)
      have hφ : ∀ s : Fin k, f' (φ s) = g' s := fun s => Classical.choose_spec ((hr' (g' s)).mpr ⟨s, rfl⟩)
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_filter] at hs ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hgs : g' s ≤ g' i := hg'.monotone (Fin.mk_le_mk.mpr hs.2)
        have hfr : f' (φ s) < f' i := lt_of_le_of_lt (hφ s ▸ hgs) hgf
        exact hf'.lt_iff_lt.mp hfr
      · intro s1 _ s2 _ heq
        exact hg'.injective (by rw [← hφ s1, ← hφ s2, heq])
    have hc1 : (Finset.univ.filter fun s : Fin k => s.val ≤ i.val).card = i.val + 1 := by
      refine (Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_).trans (Finset.card_range (i.val + 1))
      · intro s hs; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hs).2; omega)
      · intro s1 _ s2 _ h; exact Fin.ext h
      · intro m hm; exact ⟨⟨m, by have := Finset.mem_range.mp hm; have := i.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hm; dsimp only; omega⟩, rfl⟩
    have hc2 : (Finset.univ.filter fun r : Fin k => r.val < i.val).card = i.val := by
      refine (Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_).trans (Finset.card_range i.val)
      · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro r1 _ r2 _ h; exact Fin.ext h
      · intro m hm; exact ⟨⟨m, by have := Finset.mem_range.mp hm; have := i.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
    omega
  intro i
  exact le_antisymm (hle hf hg hr i) (hle hg hf (fun x => (hr x).symm) i)

private lemma extPow_subsingleton_iff (R : Type) [CommRing R] [Nontrivial R] (n k : ℕ) :
    Subsingleton (⋀[R]^k (Fin n → R)) ↔ n < k := by
  constructor
  · intro hsub
    by_contra hle
    have hkn : k ≤ n := Nat.le_of_not_lt hle
    let f : Fin k → Fin n → R := fun i j => if j.val = i.val then 1 else 0
    let detMap : (Fin n → R) [⋀^Fin k]→ₗ[R] R :=
      (Matrix.detRowAlternating (R := R) (n := Fin k)).compLinearMap
        (LinearMap.funLeft R R (Fin.castLE hkn))
    let φ : ⋀[R]^k (Fin n → R) →ₗ[R] R := exteriorPower.alternatingMapLinearEquiv detMap
    have h1 : φ (exteriorPower.ιMulti R k f) = 1 := by
      have hdet : φ (exteriorPower.ιMulti R k f) = detMap f :=
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti detMap f
      rw [hdet]
      change (Matrix.of fun i j : Fin k => f i (Fin.castLE hkn j)).det = 1
      have hmat : (Matrix.of fun i j : Fin k => f i (Fin.castLE hkn j)) = 1 := by
        ext i j; simp [f, Matrix.one_apply, Fin.ext_iff, eq_comm]
      rw [hmat, Matrix.det_one]
    have h0 : φ (exteriorPower.ιMulti R k f) = 0 := by
      have hz : exteriorPower.ιMulti R k f = (0 : ⋀[R]^k (Fin n → R)) := Subsingleton.elim _ _
      rw [hz, map_zero]
    exact one_ne_zero (h1.symm.trans h0)
  · intro hlt
    refine ⟨fun x y => ?_⟩
    suffices ∀ z : ⋀[R]^k (Fin n → R), z = 0 by rw [this x, this y]
    intro z
    have hspan : z ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R k (M := Fin n → R))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨v, rfl⟩
      let e : Fin n → Fin n → R := fun j r => if r = j then 1 else 0
      have hv : ∀ i : Fin k, v i = ∑ j : Fin n, v i j • e j := fun i => by
        funext r; simp [e]
      have hml : (exteriorPower.ιMulti R k v) =
          ∑ σ : Fin k → Fin n, (∏ i : Fin k, v i (σ i)) • exteriorPower.ιMulti R k (fun i => e (σ i)) := by
        have hv' : v = fun i => ∑ j : Fin n, v i j • e j := funext hv
        rw [hv']
        change ((exteriorPower.ιMulti R k (M := Fin n → R)).toMultilinearMap fun i => ∑ j ∈ Finset.univ, v i j • e j) = _
        rw [MultilinearMap.map_sum_finset]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h := MultilinearMap.map_smul_univ (exteriorPower.ιMulti R k (M := Fin n → R)).toMultilinearMap
          (fun i => v i (σ i)) (fun i => e (σ i))
        simpa [e] using h
      rw [hml]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hnotinj : ¬ Function.Injective σ := by
        intro hinj
        have := Fintype.card_le_of_injective σ hinj
        simp at this; omega
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨i1, i2, heq, hne⟩ := hnotinj
      rw [(exteriorPower.ιMulti R k (M := Fin n → R)).map_eq_zero_of_eq (fun i => e (σ i)) (by simp [heq]) hne,
        smul_zero]
    · rfl
    · intro a b _ _ ha hb; rw [ha, hb, add_zero]
    · intro r a _ ha; rw [ha, smul_zero]

private lemma ssyt_nonempty_iff (lam : List ℕ) (n : ℕ) (hlam : IsPartition lam) :
    Nonempty (SSYT lam n) ↔ lam.length ≤ n := by
  constructor
  · rintro ⟨T⟩
    by_contra hlt
    have hn : n < lam.length := Nat.lt_of_not_ge hlt
    let g : Fin lam.length → Fin n := fun r => T.entry r ⟨0, hlam.1 (lam.get r) (List.get_mem lam r)⟩
    have hstrict : StrictMono g := fun r1 r2 hr =>
      T.col_strict r1 r2 ⟨0, hlam.1 _ (List.get_mem lam r1)⟩ ⟨0, hlam.1 _ (List.get_mem lam r2)⟩ hr rfl
    have := Fintype.card_le_of_injective g hstrict.injective
    simp at this; omega
  · intro hle
    exact ⟨{
      entry := fun r _ => ⟨r.val, lt_of_lt_of_le r.isLt hle⟩
      row_mono := fun _ _ _ _ => le_rfl
      col_strict := fun _ _ _ _ hr _ => hr
    }⟩

private lemma ssyt_row_card (n k : ℕ) (hn : 0 < n) :
    Nat.card (SSYT [k] n) = Nat.choose (n + k - 1) k := by
  -- Bijection with monotone functions Fin k → Fin n (equivalently strictly increasing Fin k → Fin (n + k - 1))
  let toMono : SSYT [k] n ≃ (Fin k →o Fin n) :=
    { toFun := fun T => ⟨fun c => T.entry ⟨0, by simp⟩ c, fun c1 c2 h => T.row_mono ⟨0, by simp⟩ c1 c2 h⟩
      invFun := fun f =>
        { entry := fun r c => f ⟨c.val, by
            have hr0 : r.val = 0 := by have := r.isLt; simp only [List.length_singleton] at this; omega
            have hc := c.isLt
            have hget : [k].get r = k := by cases r with | mk rv hrv => have : rv = 0 := hr0; subst this; rfl
            exact lt_of_lt_of_eq hc hget⟩
          row_mono := fun r c1 c2 h => f.monotone h
          col_strict := fun r1 r2 _ _ hr _ => by exfalso; have := r1.isLt; have := r2.isLt; simp at *; omega }
      left_inv := fun T => by
        cases T with | mk entry rm cs =>
        dsimp only; congr 1; funext r c
        have hr : r = ⟨0, by simp⟩ := Fin.ext (by have := r.isLt; simp only [List.length_singleton] at this; dsimp only; omega)
        subst hr; rfl
      right_inv := fun f => by ext c; rfl }
  rw [Nat.card_congr toMono]
  -- Biject (Fin k →o Fin n) with k-subsets of Fin (n + k - 1) via c ↦ (f c).val + c.val
  let toSub : (Fin k →o Fin n) ≃ { s : Finset (Fin (n + k - 1)) // s.card = k } :=
    { toFun := fun f =>
        let g : Fin k ↪ Fin (n + k - 1) :=
          ⟨fun c => ⟨(f c).val + c.val, by have := (f c).isLt; have := c.isLt; omega⟩,
           fun c1 c2 h => by
             have hv : (f c1).val + c1.val = (f c2).val + c2.val := congr_arg Fin.val h
             by_contra hne
             rcases lt_or_gt_of_ne hne with hl | hg
             · have := f.monotone (le_of_lt hl); omega
             · have := f.monotone (le_of_lt hg); omega⟩
        ⟨Finset.univ.map g, by simp⟩
      invFun := fun ⟨s, hs⟩ =>
        let e : Fin k ≃o s := s.orderIsoOfFin hs
        ⟨fun c => ⟨(e c).val.val - c.val, by
            have hstep : ∀ (a b : Fin k), a < b → (e a).val.val + (b.val - a.val) ≤ (e b).val.val := by
              intro a b hab
              have hmono : ∀ j : ℕ, (hj : a.val + j ≤ b.val) →
                  (e a).val.val + j ≤ (e ⟨a.val + j, by omega⟩).val.val := by
                intro j
                induction j with
                | zero => intro _; simp
                | succ j ih =>
                  intro hj
                  have hlt : (e ⟨a.val + j, by omega⟩).val < (e ⟨a.val + (j + 1), by omega⟩).val :=
                    e.strictMono (by show a.val + j < a.val + (j + 1); omega)
                  have := ih (by omega)
                  have hlt' : (e ⟨a.val + j, by omega⟩).val.val < (e ⟨a.val + (j + 1), by omega⟩).val.val := hlt
                  omega
              simpa [Nat.add_sub_cancel' (le_of_lt hab)] using hmono (b.val - a.val) (by omega)
            have hlast : (e c).val.val + (k - 1 - c.val) ≤ n + k - 2 := by
              by_cases hcl : c.val = k - 1
              · have := (e c).val.isLt; omega
              · have := hstep c ⟨k - 1, by omega⟩ (by show c.val < k - 1; omega)
                have htop := (e ⟨k - 1, by omega⟩).val.isLt
                dsimp only at this; omega
            omega⟩,
         fun c1 c2 hle => by
           show (e c1).val.val - c1.val ≤ (e c2).val.val - c2.val
           rcases eq_or_lt_of_le hle with rfl | hlt
           · exact le_rfl
           · have hmono : ∀ j : ℕ, (hj : c1.val + j ≤ c2.val) →
                 (e c1).val.val + j ≤ (e ⟨c1.val + j, by omega⟩).val.val := by
               intro j
               induction j with
               | zero => intro _; simp
               | succ j ih =>
                 intro hj
                 have hlt' : (e ⟨c1.val + j, by omega⟩).val.val < (e ⟨c1.val + (j + 1), by omega⟩).val.val :=
                   e.strictMono (by show c1.val + j < c1.val + (j + 1); omega)
                 have := ih (by omega); omega
             have := hmono (c2.val - c1.val) (by omega)
             have heq : (⟨c1.val + (c2.val - c1.val), by omega⟩ : Fin k) = c2 := Fin.ext (by dsimp only; omega)
             rw [heq] at this; omega⟩
      left_inv := fun f => by
        ext c
        dsimp only
        have hstrict : StrictMono (fun i : Fin k => (⟨(f i).val + i.val, by have := (f i).isLt; have := i.isLt; omega⟩ : Fin (n + k - 1))) := by
          intro a b hab
          have := f.monotone (le_of_lt hab)
          show (f a).val + a.val < (f b).val + b.val; omega
        let g : Fin k ↪ Fin (n + k - 1) := ⟨_, hstrict.injective⟩
        have ho : ∀ i : Fin k, ((Finset.univ.map g).orderIsoOfFin (by simp) i).val = g i := by
          let s := Finset.univ.map g
          let e : Fin k ≃o s := s.orderIsoOfFin (by simp [s])
          exact strictMono_fin_eq (fun a b h => e.strictMono h) hstrict fun x => by
            constructor
            · rintro ⟨i, hi⟩
              have hx : x ∈ s := hi ▸ (e i).prop
              exact (Finset.mem_map.mp hx).imp fun j hj => hj.2
            · rintro ⟨j, hj⟩
              have hx : x ∈ s := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩
              exact ⟨e.symm ⟨x, hx⟩, congr_arg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
        change (((Finset.univ.map g).orderIsoOfFin (by simp) c).val.val - c.val) = (f c).val
        rw [ho c]; dsimp [g]; omega
      right_inv := fun ⟨s, hs⟩ => by
        apply Subtype.ext; ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        let e : Fin k ≃o s := s.orderIsoOfFin hs
        have hge : ∀ c : Fin k, c.val ≤ (e c).val.val := by
          intro c
          obtain ⟨cv, hcv⟩ := c
          induction cv with
          | zero => exact Nat.zero_le _
          | succ cv ih =>
            have hlt : (e ⟨cv, by omega⟩).val.val < (e ⟨cv + 1, hcv⟩).val.val :=
              e.strictMono (by show cv < cv + 1; omega)
            have := ih (by omega)
            dsimp only at this hlt ⊢; omega
        constructor
        · rintro ⟨c, hc⟩
          have : (e c).val = x := by
            have hc' : (e c).val.val - c.val + c.val = x.val := congr_arg Fin.val hc
            have hgc : c.val ≤ (e c).val.val := hge c
            exact Fin.ext (by omega)
          rw [← this]; exact (e c).prop
        · intro hx
          refine ⟨e.symm ⟨x, hx⟩, Fin.ext ?_⟩
          have heq := e.apply_symm_apply ⟨x, hx⟩
          have := hge (e.symm ⟨x, hx⟩)
          have hev : (e (e.symm ⟨x, hx⟩)).val.val = x.val := congr_arg (fun y : s => y.val.val) heq
          have hge' : (e.symm ⟨x, hx⟩).val ≤ (e (e.symm ⟨x, hx⟩)).val.val := hge (e.symm ⟨x, hx⟩)
          change (e (e.symm ⟨x, hx⟩)).val.val - (e.symm ⟨x, hx⟩).val + (e.symm ⟨x, hx⟩).val = x.val
          omega }
  rw [Nat.card_congr toSub, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpow : (Finset.univ.filter fun s : Finset (Fin (n + k - 1)) => s.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin (n + k - 1))) := by
    ext s; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma ssyt_col_card (n k : ℕ) :
    Nat.card (SSYT (List.replicate k 1) n) = Nat.choose n k := by
  let toSub : SSYT (List.replicate k 1) n ≃ { s : Finset (Fin n) // s.card = k } :=
    { toFun := fun T =>
        let g : Fin k ↪ Fin n :=
          ⟨fun r => T.entry ⟨r.val, by rw [List.length_replicate]; exact r.isLt⟩
              ⟨0, by have := r.isLt; simp⟩,
           fun r1 r2 h => by
             by_contra hne
             rcases lt_or_gt_of_ne hne with hl | hg
             · exact (ne_of_lt (T.col_strict ⟨r1.val, by rw [List.length_replicate]; exact r1.isLt⟩
                 ⟨r2.val, by rw [List.length_replicate]; exact r2.isLt⟩
                 ⟨0, by simp⟩ ⟨0, by simp⟩ hl rfl)) h
             · exact (ne_of_lt (T.col_strict ⟨r2.val, by rw [List.length_replicate]; exact r2.isLt⟩
                 ⟨r1.val, by rw [List.length_replicate]; exact r1.isLt⟩
                 ⟨0, by simp⟩ ⟨0, by simp⟩ hg rfl)) h.symm⟩
        ⟨Finset.univ.map g, by simp⟩
      invFun := fun ⟨s, hs⟩ =>
        let e : Fin k ≃o s := s.orderIsoOfFin hs
        { entry := fun r _ => (e ⟨r.val, lt_of_lt_of_eq r.isLt (List.length_replicate)⟩).val
          row_mono := fun _ _ _ _ => le_rfl
          col_strict := fun r1 r2 _ _ hr _ => e.strictMono hr }
      left_inv := fun T => by
        cases T with | mk entry rm cs =>
        let g : Fin k → Fin n := fun i => entry ⟨i.val, by rw [List.length_replicate]; exact i.isLt⟩ ⟨0, by simp⟩
        have hstrict : StrictMono g := fun a b hab =>
          cs ⟨a.val, by rw [List.length_replicate]; exact a.isLt⟩
            ⟨b.val, by rw [List.length_replicate]; exact b.isLt⟩
            ⟨0, by simp⟩ ⟨0, by simp⟩ hab rfl
        have ho : ∀ (s : Finset (Fin n)) (hs : s.card = k),
            (∀ x : Fin n, x ∈ s ↔ ∃ j : Fin k, g j = x) →
            ∀ i : Fin k, ((s.orderIsoOfFin hs) i).val = g i := by
          intro s hs hmem
          let e : Fin k ≃o s := s.orderIsoOfFin hs
          exact strictMono_fin_eq (fun a b h => e.strictMono h) hstrict fun x => by
            constructor
            · rintro ⟨i, hi⟩; exact (hmem x).mp (hi ▸ (e i).prop)
            · intro hx; have hx' := (hmem x).mpr hx
              exact ⟨e.symm ⟨x, hx'⟩, congr_arg Subtype.val (e.apply_symm_apply ⟨x, hx'⟩)⟩
        have hcard : (Finset.univ.map (⟨g, hstrict.injective⟩ : Fin k ↪ Fin n)).card = k := by simp
        have hentry : ∀ r c,
            (((Finset.univ.map (⟨g, hstrict.injective⟩ : Fin k ↪ Fin n)).orderIsoOfFin hcard)
              ⟨r.val, lt_of_lt_of_eq r.isLt List.length_replicate⟩).val = entry r c := by
          intro r c
          have hc : c = ⟨0, by simp⟩ := Fin.ext (by
            have hcl : c.val < (List.replicate k 1).get r := c.isLt
            simp at hcl; omega)
          subst hc
          exact ho _ hcard (fun x => by simp [Finset.mem_map]) ⟨r.val, lt_of_lt_of_eq r.isLt List.length_replicate⟩
        dsimp only
        rw [SSYT.mk.injEq]
        funext r c
        exact hentry r c
      right_inv := fun ⟨s, hs⟩ => by
        apply Subtype.ext; ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        let e : Fin k ≃o s := s.orderIsoOfFin hs
        constructor
        · rintro ⟨r, rfl⟩; exact (e r).prop
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, congr_arg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩ }
  rw [Nat.card_congr toSub, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpow : (Finset.univ.filter fun s : Finset (Fin n) => s.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext s; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sl2_part (k : Type) [Field k] [CharZero k] (m : ℕ) :
    let E := sl2E k m; let F := sl2F k m; let H := sl2H k m; let v0 := stdVec k m 0
    E.comp F - F.comp E = H ∧
    H.comp E - E.comp H = (2 : k) • E ∧
    H.comp F - F.comp H = (-2 : k) • F ∧
    E v0 = 0 ∧
    H v0 = (m : k) • v0 ∧
    (∀ j : ℕ, (F ^ j) v0 ≠ 0 ↔ j ≤ m) ∧
    (∀ c : Fin (m + 1) → k, (∑ j : Fin (m + 1), c j • (F ^ j.val) v0 = 0) → c = 0) ∧
    (∀ v : Fin (m + 1) → k, ∃ c : Fin (m + 1) → k, v = ∑ j : Fin (m + 1), c j • (F ^ j.val) v0) ∧
    (∀ W : Submodule k (Fin (m + 1) → k), W ≠ ⊥ →
      (∀ w ∈ W, E w ∈ W) → (∀ w ∈ W, F w ∈ W) → (∀ w ∈ W, H w ∈ W) → W = ⊤) := by
  intro E F H v0
  have hEF : E.comp F - F.comp E = H := by
    ext v i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, E, F, H, sl2E, sl2F, sl2H,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
    by_cases hi0 : i.val = 0
    · by_cases hm0 : m = 0
      · subst hm0; simp
      · have hlt : i.val < m := by omega
        have h1 : 0 < i.val + 1 := by omega
        have hfeq : (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp only; omega)
        rw [dif_pos hlt, dif_pos h1, dif_neg (by omega : ¬ 0 < i.val), hfeq, sub_zero, hi0]
        simp [mul_comm]
    · have hp : 0 < i.val := by omega
      by_cases hlt : i.val < m
      · have h1 : 0 < i.val + 1 := by omega
        have h2 : i.val - 1 < m := by omega
        rw [dif_pos hlt, dif_pos h1, dif_pos hp, dif_pos h2]
        have he1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp only; omega)
        have he2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp only; omega)
        rw [he1, he2, show i.val - 1 + 1 = i.val by omega,
          show m - (i.val - 1) = m - i.val + 1 by omega]
        push_cast [Nat.cast_sub (le_of_lt hlt)]; ring
      · have him : i.val = m := by omega
        have h2 : i.val - 1 < m := by omega
        rw [dif_neg hlt, dif_pos hp, dif_pos h2, zero_sub]
        have he2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp only; omega)
        rw [he2, show i.val - 1 + 1 = m by omega,
          show m - (i.val - 1) = 1 by omega, mul_one, him]
        push_cast; ring
  have hHE : H.comp E - E.comp H = (2 : k) • E := by
    ext v i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, E, H,
      sl2E, sl2H, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hHF : H.comp F - F.comp H = (-2 : k) • F := by
    ext v i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, F, H,
      sl2F, sl2H, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hp
    · rw [Nat.cast_sub (by omega : 1 ≤ i.val)]; push_cast; ring
    · ring
  have hEv0 : E v0 = 0 := by
    funext i; simp only [E, sl2E, v0, stdVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases hlt : i.val < m
    · rw [dif_pos hlt]
      have : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := fun h => by
        have := congr_arg Fin.val h; simp at this
      rw [if_neg this, mul_zero]
    · rw [dif_neg hlt]
  have hHv0 : H v0 = (m : k) • v0 := by
    funext i; simp only [H, sl2H, v0, stdVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  have hFpow : ∀ j : ℕ, (F ^ j) v0 = if h : j ≤ m then stdVec k m ⟨j, by omega⟩ else 0 := by
    intro j
    induction j with
    | zero => simp [v0]
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      by_cases hjm : j < m
      · rw [dif_pos (le_of_lt hjm), dif_pos (by omega)]
        funext i; simp only [F, sl2F, stdVec, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hp : 0 < i.val
        · rw [dif_pos hp]
          by_cases he : i.val - 1 = j
          · have hi : i = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hj : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) = ⟨j, by omega⟩ := Fin.ext he
            rw [if_pos hj, if_pos hi]
          · have hi : i ≠ ⟨j + 1, by omega⟩ := fun h => he (by have := congr_arg Fin.val h; simp at this; omega)
            have hj : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨j, by omega⟩ := fun h => he (congr_arg Fin.val h)
            rw [if_neg hj, if_neg hi]
        · rw [dif_neg hp]
          have hi : i ≠ ⟨j + 1, by omega⟩ := fun h => by have := congr_arg Fin.val h; simp at this; omega
          rw [if_neg hi]
      · by_cases hje : j = m
        · rw [hje, dif_pos le_rfl, dif_neg (by omega)]
          funext i; simp only [F, sl2F, stdVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          by_cases hp : 0 < i.val
          · rw [dif_pos hp]
            have : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨m, by omega⟩ := fun h => by
              have := congr_arg Fin.val h; dsimp only at this; have := i.isLt; omega
            rw [if_neg this]
          · rw [dif_neg hp]
        · rw [dif_neg (by omega), dif_neg (by omega), map_zero]
  have hFne : ∀ j : ℕ, (F ^ j) v0 ≠ 0 ↔ j ≤ m := by
    intro j; rw [hFpow j]
    by_cases h : j ≤ m
    · rw [dif_pos h]; refine ⟨fun _ => h, fun _ hz => ?_⟩
      have := congr_fun hz ⟨j, by omega⟩; simp [stdVec] at this
    · simp [h]
  have hsum_eval : ∀ (c : Fin (m + 1) → k) (i : Fin (m + 1)),
      (∑ j : Fin (m + 1), c j • (F ^ j.val) v0) i = c i := by
    intro c i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · rw [hFpow i.val, dif_pos (by omega)]; simp [stdVec]
    · intro j _ hj
      rw [hFpow j.val, dif_pos (by omega)]
      have : i ≠ ⟨j.val, by omega⟩ := fun h => hj (Fin.ext (congr_arg Fin.val h).symm)
      simp [stdVec, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlin : ∀ c : Fin (m + 1) → k, (∑ j : Fin (m + 1), c j • (F ^ j.val) v0 = 0) → c = 0 := by
    intro c hc; funext i; simpa [hsum_eval c i] using congr_fun hc i
  have hspan : ∀ v : Fin (m + 1) → k, ∃ c : Fin (m + 1) → k, v = ∑ j : Fin (m + 1), c j • (F ^ j.val) v0 :=
    fun v => ⟨v, by funext i; rw [hsum_eval v i]⟩
  have hirr : ∀ W : Submodule k (Fin (m + 1) → k), W ≠ ⊥ →
      (∀ w ∈ W, E w ∈ W) → (∀ w ∈ W, F w ∈ W) → (∀ w ∈ W, H w ∈ W) → W = ⊤ := by
    intro W hW hEW hFW hHW
    -- First show W contains some basis vector e_j (via Vandermonde on distinct H-eigenvalues m - 2j)
    have hpowH : ∀ (w : Fin (m + 1) → k) (t : ℕ), w ∈ W → (H ^ t) w ∈ W := by
      intro w t hw; induction t with
      | zero => simpa using hw
      | succ t ih => rw [pow_succ', Module.End.mul_apply]; exact hHW _ ih
    have hHeval : ∀ (w : Fin (m + 1) → k) (t : ℕ) (i : Fin (m + 1)),
        (H ^ t) w i = ((m : k) - 2 * (i.val : k)) ^ t * w i := by
      intro w t; induction t with
      | zero => intro i; simp
      | succ t ih =>
        intro i; rw [pow_succ', Module.End.mul_apply]
        change ((m : k) - 2 * (i.val : k)) * ((H ^ t) w i) = _
        rw [ih i]; ring
    obtain ⟨w, hwW, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (m + 1), w j0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hwne (funext hall)
    -- Lagrange interpolation polynomial for eigenvalue λ_{j0} = m - 2 j0
    let eig : Fin (m + 1) → k := fun i => (m : k) - 2 * (i.val : k)
    have heig_inj : Function.Injective eig := fun a b h => by
      have : (2 : k) * (a.val : k) = (2 : k) * (b.val : k) := by dsimp [eig] at h; linear_combination -h
      have : (a.val : k) = (b.val : k) := mul_left_cancel₀ (by norm_num) this
      exact Fin.ext (Nat.cast_injective this)
    let P : Polynomial k := ∏ i ∈ Finset.univ.erase j0,
      Polynomial.C ((eig j0 - eig i)⁻¹) * (Polynomial.X - Polynomial.C (eig i))
    have hP_eval : ∀ i : Fin (m + 1), P.eval (eig i) = if i = j0 then 1 else 0 := by
      intro i
      simp only [P, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X]
      by_cases hi : i = j0
      · subst hi; rw [if_pos rfl]
        refine Finset.prod_eq_one fun r hr => ?_
        have hne : eig i - eig r ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hr).1 (heig_inj h.symm))
        exact inv_mul_cancel₀ hne
      · rw [if_neg hi]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩) ?_
        simp
    have hPw_mem : Polynomial.aeval H P w ∈ W := by
      have : ∀ Q : Polynomial k, Polynomial.aeval H Q w ∈ W := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add a b iha ihb => rw [map_add, LinearMap.add_apply]; exact W.add_mem iha ihb
        | monomial d r =>
          rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
            Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply]
          exact W.smul_mem r (hpowH w d hwW)
      exact this P
    have hPw_eq : Polynomial.aeval H P w = w j0 • stdVec k m j0 := by
      have heval : ∀ (Q : Polynomial k) (i : Fin (m + 1)),
          Polynomial.aeval H Q w i = Q.eval (eig i) * w i := by
        intro Q i
        induction Q using Polynomial.induction_on' with
        | add a b iha ihb => simp [map_add, iha, ihb, add_mul]
        | monomial d r =>
          rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
            Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
            Pi.smul_apply, smul_eq_mul, hHeval w d i, Polynomial.eval_monomial]
          ring
      funext i; rw [heval P i, hP_eval i]
      by_cases hi : i = j0
      · subst hi; simp [stdVec]
      · simp [stdVec, hi]
    have hej0_mem : stdVec k m j0 ∈ W := by
      rw [hPw_eq] at hPw_mem
      simpa [smul_smul, inv_mul_cancel₀ hj0] using W.smul_mem (w j0)⁻¹ hPw_mem
    -- Raise e_{j0} to v0 = e_0 using E^{j0}
    have hE_step : ∀ j : Fin (m + 1), stdVec k m j ∈ W → j.val = 0 ∨ stdVec k m ⟨j.val - 1, by omega⟩ ∈ W := by
      intro j hj
      by_cases hz : j.val = 0
      · left; exact hz
      · right
        have hEw : E (stdVec k m j) = (((j.val) * (m - (j.val - 1)) : ℕ) : k) • stdVec k m ⟨j.val - 1, by omega⟩ := by
          funext i; simp only [E, sl2E, stdVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
          by_cases hlt : i.val < m
          · rw [dif_pos hlt]
            by_cases hi : i.val = j.val - 1
            · have hi1 : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp only; omega)
              have hi2 : i = ⟨j.val - 1, by omega⟩ := Fin.ext hi
              rw [if_pos hi1, if_pos hi2, hi, show j.val - 1 + 1 = j.val by omega, mul_one]
            · have hi1 : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ≠ j := fun h => hi (by have := congr_arg Fin.val h; dsimp only at this; omega)
              have hi2 : i ≠ ⟨j.val - 1, by omega⟩ := fun h => hi (congr_arg Fin.val h)
              rw [if_neg hi1, if_neg hi2, mul_zero, mul_zero]
          · rw [dif_neg hlt]
            have hi2 : i ≠ ⟨j.val - 1, by omega⟩ := fun h => by
              have := congr_arg Fin.val h; dsimp only at this; have := j.isLt; omega
            rw [if_neg hi2, mul_zero]
        have hcoeff_ne : (((j.val) * (m - (j.val - 1)) : ℕ) : k) ≠ 0 := by
          exact_mod_cast (Nat.mul_ne_zero hz (by have := j.isLt; omega))
        have hmem := hEW _ hj; rw [hEw] at hmem
        have hsm := W.smul_mem ((((j.val) * (m - (j.val - 1)) : ℕ) : k))⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at hsm
    have hv0_mem : v0 ∈ W := by
      have hdesc : ∀ r : ℕ, (hr : r ≤ m) → stdVec k m ⟨r, by omega⟩ ∈ W → v0 ∈ W := by
        intro r
        induction r with
        | zero => intro _ h; exact h
        | succ r ih =>
          intro hr h
          have hstep := hE_step ⟨r + 1, by omega⟩ h
          rcases hstep with hz | hprev
          · simp at hz
          · exact ih (by omega) hprev
      exact hdesc j0.val (by omega) hej0_mem
    -- Lower v0 to every (F^j) v0 ∈ W
    have hF_mem : ∀ j : ℕ, (F ^ j) v0 ∈ W := by
      intro j; induction j with
      | zero => simpa using hv0_mem
      | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hFW _ ih
    rw [eq_top_iff]
    intro v _
    obtain ⟨c, hc⟩ := hspan v
    rw [hc]
    exact W.sum_mem fun j _ => W.smul_mem (c j) (hF_mem j.val)
  exact ⟨hEF, hHE, hHF, hEv0, hHv0, hFne, hlin, hspan, hirr⟩

end OMAMo37684Proof

theorem OMA.solution : type_of% @OMA.S_mo_37684.main := by
  intro R _ _ n
  exact ⟨OMAMo37684Proof.extPow_subsingleton_iff R n,
    (fun lam => OMAMo37684Proof.ssyt_nonempty_iff lam n),
    OMAMo37684Proof.ssyt_row_card n,
    OMAMo37684Proof.ssyt_col_card n,
    OMAMo37684Proof.sl2_part⟩
