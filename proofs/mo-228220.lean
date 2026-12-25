import OMAStatements.S_mo_228220
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228220.main := by
  intro n hn
  have hcard : ∀ m : ℕ,
      ((Finset.univ : Finset (Fin (m + 1) → Fin (m + 1))).filter
        (fun f => ∀ i j : Fin (m + 1), i ≤ j → f i ≤ f j)).card = (2 * m + 1).choose m := by
    intro m
    -- Stars and bars: weakly increasing f : Fin (m+1) -> Fin (m+1) bijects with strictly increasing g : Fin (m+1) -> Fin (2*m+1)
    let toSet : (Fin (m + 1) → Fin (m + 1)) → Finset (Fin (2 * m + 1)) :=
      fun f => Finset.univ.image fun i : Fin (m + 1) => ⟨(f i).val + i.val, by omega⟩
    let S := (Finset.univ : Finset (Fin (m + 1) → Fin (m + 1))).filter
        (fun f => ∀ i j : Fin (m + 1), i ≤ j → f i ≤ f j)
    let T := (Finset.univ : Finset (Fin (2 * m + 1))).powersetCard (m + 1)
    have hbij : S.card = T.card := by
      refine Finset.card_bij (fun f _ => toSet f) ?_ ?_ ?_
      · intro f hf
        have hmono : ∀ i j : Fin (m + 1), i ≤ j → f i ≤ f j := (Finset.mem_filter.mp hf).2
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective]
        · exact Finset.card_fin (m + 1)
        · intro i j hij
          have hv : (f i).val + i.val = (f j).val + j.val := congr_arg Fin.val hij
          rcases lt_trichotomy i j with hlt | heq | hgt
          · have := hmono i j hlt.le; omega
          · exact heq
          · have := hmono j i hgt.le; omega
      · intro f hf g hg hfg
        have hmf : ∀ i j : Fin (m + 1), i ≤ j → f i ≤ f j := (Finset.mem_filter.mp hf).2
        have hmg : ∀ i j : Fin (m + 1), i ≤ j → g i ≤ g j := (Finset.mem_filter.mp hg).2
        let embF : Fin (m + 1) → Fin (2 * m + 1) := fun i => ⟨(f i).val + i.val, by omega⟩
        let embG : Fin (m + 1) → Fin (2 * m + 1) := fun i => ⟨(g i).val + i.val, by omega⟩
        have hsmF : StrictMono embF := fun i j hij => by
          have hle : (f i).val ≤ (f j).val := Fin.le_def.mp (hmf i j hij.le)
          have hlt : i.val < j.val := Fin.lt_def.mp hij
          exact Fin.lt_def.mpr (by dsimp [embF]; omega)
        have hsmG : StrictMono embG := fun i j hij => by
          have hle : (g i).val ≤ (g j).val := Fin.le_def.mp (hmg i j hij.le)
          have hlt : i.val < j.val := Fin.lt_def.mp hij
          exact Fin.lt_def.mpr (by dsimp [embG]; omega)
        have hrange : ∀ x, (∃ a, embF a = x) ↔ (∃ a, embG a = x) := fun x => by
          have hx := congr_arg (x ∈ ·) hfg
          simpa [toSet, embF, embG] using hx
        have heq_all : ∀ k : ℕ, (hk : k < m + 1) → embF ⟨k, hk⟩ = embG ⟨k, hk⟩ := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ih =>
            intro hk
            rcases lt_trichotomy (embF ⟨k, hk⟩) (embG ⟨k, hk⟩) with hlt | heq | hgt
            · obtain ⟨j, hj⟩ := (hrange _).mp ⟨⟨k, hk⟩, rfl⟩
              have hjl : j < ⟨k, hk⟩ := by
                by_contra hge; push Not at hge
                exact not_le_of_gt (hj.symm ▸ hlt) (hsmG.monotone hge)
              have hjv : j.val < k := Fin.lt_def.mp hjl
              have h1 := ih j.val hjv j.isLt
              have hfin : (⟨j.val, j.isLt⟩ : Fin (m + 1)) = j := Fin.eta j j.isLt
              rw [hfin, hj] at h1
              exact absurd (hsmF.injective h1) (ne_of_lt hjl)
            · exact heq
            · obtain ⟨j, hj⟩ := (hrange _).mpr ⟨⟨k, hk⟩, rfl⟩
              have hjl : j < ⟨k, hk⟩ := by
                by_contra hge; push Not at hge
                exact not_le_of_gt (hj.symm ▸ hgt) (hsmF.monotone hge)
              have hjv : j.val < k := Fin.lt_def.mp hjl
              have h1 := ih j.val hjv j.isLt
              have hfin : (⟨j.val, j.isLt⟩ : Fin (m + 1)) = j := Fin.eta j j.isLt
              rw [hfin, hj] at h1
              exact absurd (hsmG.injective h1.symm) (ne_of_lt hjl)
        funext i
        have hi := congr_arg Fin.val (heq_all i.val i.isLt)
        exact Fin.ext (by dsimp [embF, embG] at hi; omega)
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        let e : Fin (m + 1) ↪o Fin (2 * m + 1) := s.orderEmbOfFin hs.2
        have hlb : ∀ i : Fin (m + 1), i.val ≤ (e i).val := by
          intro i
          induction i using Fin.induction with
          | zero => exact Nat.zero_le _
          | succ k ih =>
            have hlt : (e k.castSucc).val < (e k.succ).val := Fin.lt_def.mp (e.strictMono k.castSucc_lt_succ)
            have hcv : k.castSucc.val = k.val := Fin.val_castSucc k
            have hsv : k.succ.val = k.val + 1 := Fin.val_succ k
            omega
        have hstep : ∀ (i : Fin (m + 1)) (d : ℕ) (hd : i.val + d ≤ m),
            (e i).val + d ≤ (e ⟨i.val + d, by omega⟩).val := by
          intro i d
          induction d with
          | zero => intro _; simp
          | succ d ihd =>
            intro hd
            have h1 := ihd (by omega)
            have hlt : (e ⟨i.val + d, by omega⟩).val < (e ⟨i.val + (d + 1), by omega⟩).val :=
              Fin.lt_def.mp (e.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
            omega
        have hub : ∀ i : Fin (m + 1), (e i).val ≤ m + i.val := by
          intro i
          have hlast := hstep i (m - i.val) (by omega)
          have hle := (e ⟨i.val + (m - i.val), by omega⟩).isLt
          omega
        let f : Fin (m + 1) → Fin (m + 1) := fun i => ⟨(e i).val - i.val, by have := hub i; have := hlb i; omega⟩
        have hf_mono : ∀ i j : Fin (m + 1), i ≤ j → f i ≤ f j := by
          intro i j hij
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · have hv : i.val < j.val := Fin.lt_def.mp hlt
            have hj := hstep i (j.val - i.val) (by omega)
            have hjeq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (m + 1)) = j :=
              Fin.ext (Nat.add_sub_of_le hv.le)
            rw [hjeq] at hj
            exact Fin.le_def.mpr (by dsimp [f]; have := hlb i; have := hlb j; omega)
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_mono⟩, ?_⟩
        ext x
        simp only [toSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          have hval : (⟨(f i).val + i.val, by omega⟩ : Fin (2 * m + 1)) = e i := Fin.ext (by
            dsimp [f]; have := hlb i; omega)
          rw [hval]
          exact Finset.orderEmbOfFin_mem s hs.2 i
        · intro hx
          have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨i, rfl⟩ := hmem
          exact ⟨i, Fin.ext (by dsimp [f]; have := hlb i; omega)⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_fin]
    have hch : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      rw [← Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)]
      congr 1; omega
    exact hch
  exact hcard n
