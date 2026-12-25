import OMAStatements.S_mo_447853
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447853.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n c h0 hlast
    have hpar : ∀ {m : ℕ} (f : Fin (m + 2) → Bool),
        (OMA.S_mo_447853.bichromEdges f).card % 2 = if f 0 = f (Fin.last (m + 1)) then 0 else 1 := by
      intro m
      induction m with
      | zero =>
        intro f
        have huniv : Finset.univ = ({0} : Finset (Fin 1)) := by decide
        unfold OMA.S_mo_447853.bichromEdges
        rw [huniv]
        cases hf0 : f 0 <;> cases hf1 : f 1 <;> simp [Finset.filter_singleton, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.last, hf0, hf1]
      | succ k ih =>
        intro f
        let f' : Fin (k + 2) → Bool := fun j ↦ f j.castSucc
        have hih := ih f'
        have hcard : (OMA.S_mo_447853.bichromEdges f).card =
            (OMA.S_mo_447853.bichromEdges f').card +
              if f (Fin.last (k + 1)).castSucc ≠ f (Fin.last (k + 2)) then 1 else 0 := by
          unfold OMA.S_mo_447853.bichromEdges
          conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ (Fin.last (k + 1)))]
          have hlast_eq : (Fin.last (k + 1)).succ = Fin.last (k + 2) := rfl
          rw [Finset.filter_insert, hlast_eq]
          have hnotmem : Fin.last (k + 1) ∉ (Finset.univ.erase (Fin.last (k + 1))) :=
            Finset.notMem_erase _ _
          have hnotmem_f : Fin.last (k + 1) ∉ (Finset.univ.erase (Fin.last (k + 1))).filter
              (fun i : Fin (k + 2) ↦ f i.castSucc ≠ f i.succ) :=
            fun hm ↦ hnotmem (Finset.mem_of_mem_filter _ hm)
          have hmap : ((Finset.univ.filter (fun i : Fin (k + 1) ↦ f' i.castSucc ≠ f' i.succ)).image Fin.castSucc) =
              (Finset.univ.erase (Fin.last (k + 1))).filter (fun i : Fin (k + 2) ↦ f i.castSucc ≠ f i.succ) := by
            ext j
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro ⟨i, hi, rfl⟩
              exact ⟨⟨(Fin.castSucc_lt_last i).ne, trivial⟩, hi⟩
            · rintro ⟨⟨hne, _⟩, hj⟩
              refine ⟨j.castPred hne, ?_, Fin.castSucc_castPred j hne⟩
              have hsucc : (j.castPred hne).succ.castSucc = j.succ := Fin.ext (by simp)
              simpa [f', Fin.castSucc_castPred j hne, hsucc] using hj
          have hcard_eq : ((Finset.univ.erase (Fin.last (k + 1))).filter
              (fun i : Fin (k + 2) ↦ f i.castSucc ≠ f i.succ)).card =
              (Finset.univ.filter (fun i : Fin (k + 1) ↦ f' i.castSucc ≠ f' i.succ)).card := by
            rw [← hmap, Finset.card_image_of_injective _ (Fin.castSucc_injective (k + 1))]
          split_ifs with hlast_ne
          · rw [Finset.card_insert_of_notMem hnotmem_f, hcard_eq]
          · rw [hcard_eq, add_zero]
        rw [hcard]
        have hf'0 : f' 0 = f 0 := rfl
        have hf'last : f' (Fin.last (k + 1)) = f (Fin.last (k + 1)).castSucc := rfl
        rw [hf'0, hf'last] at hih
        cases ha : f 0 <;> cases hb : f (Fin.last (k + 1)).castSucc <;> cases hc : f (Fin.last (k + 2)) <;>
          simp [ha, hb, hc] at hih ⊢ <;> omega
    have hodd_mod : (OMA.S_mo_447853.bichromEdges c).card % 2 = 1 := by
      rw [hpar c, h0, hlast]; decide
    have hodd : Odd (OMA.S_mo_447853.bichromEdges c).card := Nat.odd_iff.mpr hodd_mod
    have hne : (OMA.S_mo_447853.bichromEdges c).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty] at hodd_mod
      omega
    exact ⟨hodd, hne⟩
  · intro T E _ _ inc _
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  · intro T E _ _ inc _ marked _ rainbow hedge htri hbdry
    classical
    have hsum : (∑ t : T, (Finset.univ.filter (fun e : E ↦ inc t e ∧ marked e)).card) =
        ∑ e ∈ Finset.univ.filter marked, (Finset.univ.filter (fun t : T ↦ inc t e)).card := by
      simp_rw [Finset.card_filter, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hm : marked e <;> simp [hm]
    by_contra hno
    push Not at hno
    have hlhs_even : (∑ t : T, (Finset.univ.filter (fun e : E ↦ inc t e ∧ marked e)).card) % 2 = 0 := by
      have hev : ∀ t : T, (Finset.univ.filter (fun e : E ↦ inc t e ∧ marked e)).card % 2 = 0 := by
        intro t
        rcases (htri t).2 (hno t) with h0 | h2 <;> omega
      rw [Finset.sum_nat_mod, Finset.sum_eq_zero fun t _ ↦ hev t, Nat.zero_mod]
    have hrhs_mod : (∑ e ∈ Finset.univ.filter marked, (Finset.univ.filter (fun t : T ↦ inc t e)).card) % 2 =
        (Finset.univ.filter (fun e : E ↦ marked e ∧ (Finset.univ.filter (fun t : T ↦ inc t e)).card = 1)).card % 2 := by
      have hterm : ∀ e ∈ Finset.univ.filter marked,
          (Finset.univ.filter (fun t : T ↦ inc t e)).card % 2 =
            if (Finset.univ.filter (fun t : T ↦ inc t e)).card = 1 then 1 else 0 := by
        intro e he
        rcases hedge e (Finset.mem_filter.mp he).2 with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [Finset.sum_nat_mod, Finset.sum_congr rfl hterm, ← Finset.card_filter, Finset.filter_filter]
    rw [hsum, hrhs_mod] at hlhs_even
    have hbdry_mod : (Finset.univ.filter (fun e : E ↦ marked e ∧ (Finset.univ.filter (fun t : T ↦ inc t e)).card = 1)).card % 2 = 1 :=
      Nat.odd_iff.mp hbdry
    omega
