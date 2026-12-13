import OMAStatements.S_mo_384331
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset

open OMA.S_mo_384331

private lemma card_vertex (n : ℕ) : Fintype.card (Vertex n) = Nat.choose n 2 := by
  have h1 : Fintype.card (Vertex n) =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma degree_johnson (n : ℕ) (S : Vertex n) :
    (johnsonGraph n).degree S = 2 * (n - 2) := by
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp S.2
  let R : Finset (Fin n) := Finset.univ \ S.1
  have hR : R.card = n - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, S.2]
  let f : Bool × {c : Fin n // c ∈ R} → Vertex n := fun ⟨flg, c⟩ =>
    if flg then
      ⟨{a, c.1}, Finset.card_pair (fun h =>
        (Finset.mem_sdiff.mp c.2).2 (h ▸ hS ▸ Finset.mem_insert_self a {b}))⟩
    else
      ⟨{b, c.1}, Finset.card_pair (fun h =>
        (Finset.mem_sdiff.mp c.2).2 (h ▸ hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))⟩
  have hf_adj : ∀ x, (johnsonGraph n).Adj S (f x) := by
    rintro ⟨flg, ⟨c, hc⟩⟩
    have hcS : c ∉ S.1 := (Finset.mem_sdiff.mp hc).2
    have hca : c ≠ a := fun h => hcS (h ▸ hS ▸ Finset.mem_insert_self a {b})
    have hcb : c ≠ b := fun h => hcS (h ▸ hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    cases flg
    · show (S.1 ∩ {b, c}).card = 1
      have : S.1 ∩ {b, c} = {b} := by
        ext x; simp [hS, hca, hcb]
      rw [this, Finset.card_singleton]
    · show (S.1 ∩ {a, c}).card = 1
      have : S.1 ∩ {a, c} = {a} := by
        ext x; simp [hS, hca, hcb]
      rw [this, Finset.card_singleton]
  have hf_inj : Function.Injective f := by
    rintro ⟨flg1, ⟨c1, hc1⟩⟩ ⟨flg2, ⟨c2, hc2⟩⟩ h
    have hc1S : c1 ∉ S.1 := (Finset.mem_sdiff.mp hc1).2
    have hc2S : c2 ∉ S.1 := (Finset.mem_sdiff.mp hc2).2
    have h1a : c1 ≠ a := fun e => hc1S (e ▸ hS ▸ Finset.mem_insert_self a {b})
    have h1b : c1 ≠ b := fun e => hc1S (e ▸ hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have h2a : c2 ≠ a := fun e => hc2S (e ▸ hS ▸ Finset.mem_insert_self a {b})
    have h2b : c2 ≠ b := fun e => hc2S (e ▸ hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hv := congrArg Subtype.val h
    cases flg1 <;> cases flg2 <;> simp only [f, ↓reduceIte, Bool.false_eq_true] at hv
    · have : c1 = c2 := by
        have hm : c1 ∈ ({b, c2} : Finset (Fin n)) := hv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c1)
        simp [h1b] at hm; exact hm
      subst this; rfl
    · exfalso
      have hm : a ∈ ({b, c1} : Finset (Fin n)) := hv.symm ▸ Finset.mem_insert_self a {c2}
      simp [hab, h1a.symm] at hm
    · exfalso
      have hm : a ∈ ({b, c2} : Finset (Fin n)) := hv ▸ Finset.mem_insert_self a {c1}
      simp [hab, h2a.symm] at hm
    · have : c1 = c2 := by
        have hm : c1 ∈ ({a, c2} : Finset (Fin n)) := hv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c1)
        simp [h1a] at hm; exact hm
      subst this; rfl
  have hf_surj : ∀ T ∈ (johnsonGraph n).neighborFinset S, ∃ x, f x = T := by
    intro T hT
    rw [SimpleGraph.mem_neighborFinset] at hT
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hT
    have huS : u ∈ S.1 := (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).1
    have huT : u ∈ T.1 := (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).2
    obtain ⟨x, y, hxy, hT2⟩ := Finset.card_eq_two.mp T.2
    have huxy : u = x ∨ u = y := by simpa [hT2] using huT
    have hex : ∃ c, c ≠ u ∧ c ∉ S.1 ∧ T.1 = {u, c} := by
      rcases huxy with rfl | rfl
      · refine ⟨y, hxy.symm, ?_, hT2⟩
        intro hyS
        have hyI : y ∈ S.1 ∩ T.1 := Finset.mem_inter.mpr ⟨hyS, hT2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
        rw [hu, Finset.mem_singleton] at hyI
        exact hxy hyI.symm
      · refine ⟨x, hxy, ?_, by rw [hT2, Finset.pair_comm]⟩
        intro hxS
        have hxI : x ∈ S.1 ∩ T.1 := Finset.mem_inter.mpr ⟨hxS, hT2 ▸ Finset.mem_insert_self x {u}⟩
        rw [hu, Finset.mem_singleton] at hxI
        exact hxy hxI
    obtain ⟨c, _, hcS, hTuc⟩ := hex
    have hcR : c ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcS⟩
    have huab : u = a ∨ u = b := by simpa [hS] using huS
    rcases huab with rfl | rfl
    · exact ⟨⟨true, ⟨c, hcR⟩⟩, Subtype.ext hTuc.symm⟩
    · exact ⟨⟨false, ⟨c, hcR⟩⟩, Subtype.ext hTuc.symm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij : (johnsonGraph n).neighborFinset S = Finset.univ.image f := by
    ext T
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · exact hf_surj T
    · rintro ⟨x, rfl⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hf_adj x)
  rw [hbij, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, hR]

theorem OMA.solution : type_of% @OMA.S_mo_384331.main := by
  intro n
  refine ⟨card_vertex n, degree_johnson n, ?_⟩
  intro _ S T hST
  by_cases h1 : (johnsonGraph n).Adj S T
  · exact ⟨SimpleGraph.Walk.cons h1 .nil, by simp⟩
  · change (S.1 ∩ T.1).card ≠ 1 at h1
    have hle : (S.1 ∩ T.1).card ≤ 2 := by
      calc (S.1 ∩ T.1).card ≤ S.1.card := Finset.card_le_card Finset.inter_subset_left
        _ = 2 := S.2
    have hne2 : (S.1 ∩ T.1).card ≠ 2 := by
      intro h2
      have hsub1 : S.1 ∩ T.1 = S.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub2 : S.1 ∩ T.1 = T.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hST (Subtype.ext (hsub1.symm.trans hsub2))
    have h0 : (S.1 ∩ T.1).card = 0 := by omega
    have hdisj : Disjoint S.1 T.1 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.1.card by omega)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < T.1.card by omega)
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
    let U : Vertex n := ⟨{a, b}, Finset.card_pair hab⟩
    have hSU : (johnsonGraph n).Adj S U := by
      show (S.1 ∩ {a, b}).card = 1
      have hbS : b ∉ S.1 := Finset.disjoint_right.mp hdisj hb
      have : S.1 ∩ {a, b} = {a} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxS, rfl | rfl⟩
          · rfl
          · exact absurd hxS hbS
        · rintro rfl; exact ⟨ha, Or.inl rfl⟩
      rw [this, Finset.card_singleton]
    have hUT : (johnsonGraph n).Adj U T := by
      show ({a, b} ∩ T.1).card = 1
      have haT : a ∉ T.1 := Finset.disjoint_left.mp hdisj ha
      have : ({a, b} : Finset (Fin n)) ∩ T.1 = {b} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hxT⟩
          · exact absurd hxT haT
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hb⟩
      rw [this, Finset.card_singleton]
    exact ⟨SimpleGraph.Walk.cons hSU (SimpleGraph.Walk.cons hUT .nil), by simp⟩
