import OMAStatements.S_mo_385740
import Mathlib

open OMA.S_mo_385740

theorem OMA.solution : type_of% @OMA.S_mo_385740.main := by
  intro n hn G H ⟨σ, hσ, hcard⟩
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let z0 : Fin n := ⟨0, by omega⟩
  have ha_v : a.val = n - 2 := rfl
  have hb_v : b.val = n - 1 := rfl
  have hz_v : z0.val = 0 := rfl
  have hge : ∀ w : Fin n, ¬ w.val < n - 2 → w = a ∨ w = b := by
    intro w hw; have := w.isLt
    by_cases h : w.val = n - 2
    · exact Or.inl (Fin.ext (by rw [h, ha_v]))
    · exact Or.inr (Fin.ext (by rw [hb_v]; omega))
  have hσ_ge : ∀ w : Fin n, ¬ w.val < n - 2 → ¬ (σ w).val < n - 2 := by
    intro w hw hlt
    have hinv : σ (σ w) = σ w := hσ (σ w) hlt
    have : σ w = w := σ.injective hinv
    rw [this] at hlt; exact hw hlt
  have hne_ab : a ≠ b := fun h => by
    have := congrArg Fin.val h; rw [ha_v, hb_v] at this; omega
  have hσ_ab : (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a) := by
    rcases hge (σ a) (hσ_ge a (by rw [ha_v]; omega)) with ha | ha <;>
    rcases hge (σ b) (hσ_ge b (by rw [hb_v]; omega)) with hb | hb
    · exact absurd (σ.injective (ha.trans hb.symm)) hne_ab
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (σ.injective (ha.trans hb.symm)) hne_ab
  have hfix_img : ∀ (v : Fin n) (e : deleted G v ≃g deleted H (σ v))
      (he : ∀ x : {x : Fin n // x ≠ v}, x.val.val < n - 2 → (e x).val = x.val)
      (x : {x : Fin n // x ≠ v}), ¬ x.val.val < n - 2 → ¬ (e x).val.val < n - 2 := by
    intro v e he x hx hlt
    have hne : (e x).val ≠ v := by
      intro hveq
      have hprop : (e x).val ≠ σ v := (e x).property
      have hfixv : σ v = v := by rw [← hveq]; exact hσ (e x).val hlt
      exact hprop (hveq.trans hfixv.symm)
    have heq := he ⟨(e x).val, hne⟩ hlt
    have : (⟨(e x).val, hne⟩ : {x : Fin n // x ≠ v}) = x := e.injective (Subtype.ext heq)
    have : x.val = (e x).val := (congrArg Subtype.val this).symm
    rw [this] at hx; exact hx hlt
  have h_adj_lab_lab : ∀ u v : Fin n, u.val < n - 2 → v.val < n - 2 →
      (H.Adj (σ u) (σ v) ↔ G.Adj u v) := by
    intro u v hu hv
    obtain ⟨ea, hea⟩ := hcard a
    have hua : u ≠ a := fun h => by have := congrArg Fin.val h; rw [ha_v] at this; omega
    have hva : v ≠ a := fun h => by have := congrArg Fin.val h; rw [ha_v] at this; omega
    rw [hσ u hu, hσ v hv]
    have h1 := hea ⟨u, hua⟩ hu
    have h2 := hea ⟨v, hva⟩ hv
    have hm : H.Adj (ea ⟨u, hua⟩).val (ea ⟨v, hva⟩).val ↔ G.Adj u v := ea.map_rel_iff'
    rwa [h1, h2] at hm
  have h_adj_lab_a : ∀ u : Fin n, u.val < n - 2 → (H.Adj (σ u) (σ a) ↔ G.Adj u a) := by
    intro u hu
    obtain ⟨eb, heb⟩ := hcard b
    have hub : u ≠ b := fun h => by have := congrArg Fin.val h; rw [hb_v] at this; omega
    have heb_a : (eb ⟨a, hne_ab⟩).val = σ a := by
      have hge_ea := hfix_img b eb heb ⟨a, hne_ab⟩ (by rw [ha_v]; omega)
      have hne_sb : (eb ⟨a, hne_ab⟩).val ≠ σ b := (eb ⟨a, hne_ab⟩).property
      rcases hge (eb ⟨a, hne_ab⟩).val hge_ea with ha1 | hb1 <;>
        rcases hσ_ab with ⟨hsa, hsb⟩ | ⟨hsa, hsb⟩
      · rw [ha1, hsa]
      · exact absurd (ha1.trans hsb.symm) hne_sb
      · exact absurd (hb1.trans hsb.symm) hne_sb
      · rw [hb1, hsa]
    rw [hσ u hu]
    have h1 := heb ⟨u, hub⟩ hu
    have hm : H.Adj (eb ⟨u, hub⟩).val (eb ⟨a, hne_ab⟩).val ↔ G.Adj u a := eb.map_rel_iff'
    rwa [h1, heb_a] at hm
  have h_adj_lab_b : ∀ u : Fin n, u.val < n - 2 → (H.Adj (σ u) (σ b) ↔ G.Adj u b) := by
    intro u hu
    obtain ⟨ea, hea⟩ := hcard a
    have hua : u ≠ a := fun h => by have := congrArg Fin.val h; rw [ha_v] at this; omega
    have hba : b ≠ a := hne_ab.symm
    have hea_b : (ea ⟨b, hba⟩).val = σ b := by
      have hge_eb := hfix_img a ea hea ⟨b, hba⟩ (by rw [hb_v]; omega)
      have hne_sa : (ea ⟨b, hba⟩).val ≠ σ a := (ea ⟨b, hba⟩).property
      rcases hge (ea ⟨b, hba⟩).val hge_eb with ha1 | hb1 <;>
        rcases hσ_ab with ⟨hsa, hsb⟩ | ⟨hsa, hsb⟩
      · exact absurd (ha1.trans hsa.symm) hne_sa
      · rw [ha1, hsb]
      · rw [hb1, hsb]
      · exact absurd (hb1.trans hsa.symm) hne_sa
    rw [hσ u hu]
    have h1 := hea ⟨u, hua⟩ hu
    have hm : H.Adj (ea ⟨u, hua⟩).val (ea ⟨b, hba⟩).val ↔ G.Adj u b := ea.map_rel_iff'
    rwa [h1, hea_b] at hm
  have h_adj_ab : H.Adj (σ a) (σ b) ↔ G.Adj a b := by
    obtain ⟨e0, he0⟩ := hcard z0
    have haz : a ≠ z0 := fun h => by have := congrArg Fin.val h; rw [ha_v, hz_v] at this; omega
    have hbz : b ≠ z0 := fun h => by have := congrArg Fin.val h; rw [hb_v, hz_v] at this; omega
    have hrel : H.Adj (e0 ⟨a, haz⟩).val (e0 ⟨b, hbz⟩).val ↔ G.Adj a b := e0.map_rel_iff'
    have hne : (e0 ⟨a, haz⟩).val ≠ (e0 ⟨b, hbz⟩).val := fun h =>
      hne_ab (congrArg Subtype.val (e0.injective (Subtype.ext h)))
    have hpair : H.Adj (σ a) (σ b) ↔ H.Adj (e0 ⟨a, haz⟩).val (e0 ⟨b, hbz⟩).val := by
      rcases hge (e0 ⟨a, haz⟩).val (hfix_img z0 e0 he0 ⟨a, haz⟩ (by rw [ha_v]; omega)) with h1 | h1 <;>
      rcases hge (e0 ⟨b, hbz⟩).val (hfix_img z0 e0 he0 ⟨b, hbz⟩ (by rw [hb_v]; omega)) with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rcases hσ_ab with ⟨hsa, hsb⟩ | ⟨hsa, hsb⟩
        · rw [h1, h2, hsa, hsb]
        · rw [h1, h2, hsa, hsb]; exact H.adj_comm _ _
      · rcases hσ_ab with ⟨hsa, hsb⟩ | ⟨hsa, hsb⟩
        · rw [h1, h2, hsa, hsb]; exact H.adj_comm _ _
        · rw [h1, h2, hsa, hsb]
      · exact absurd (h1.trans h2.symm) hne
    exact hpair.trans hrel
  refine ⟨⟨σ, ?_⟩, hσ⟩
  intro u v
  by_cases hu : u.val < n - 2
  · by_cases hv : v.val < n - 2
    · exact h_adj_lab_lab u v hu hv
    · rcases hge v hv with rfl | rfl
      · exact h_adj_lab_a u hu
      · exact h_adj_lab_b u hu
  · by_cases hv : v.val < n - 2
    · rcases hge u hu with rfl | rfl
      · rw [H.adj_comm, G.adj_comm]; exact h_adj_lab_a v hv
      · rw [H.adj_comm, G.adj_comm]; exact h_adj_lab_b v hv
    · rcases hge u hu with rfl | rfl <;> rcases hge v hv with rfl | rfl
      · simp
      · exact h_adj_ab
      · rw [H.adj_comm, G.adj_comm]; exact h_adj_ab
      · simp
