import OMAStatements.S_mo_476186
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476186.main := by
  intro I D _ hne c
  constructor
  · rintro ⟨d, hd⟩ e f
    exact ⟨d, fun i => ⟨hd e i, hd f i⟩⟩
  · intro hpair
    classical
    have hfin : ∀ (S : Finset I), ∃ d : D, ∀ e : D, ∀ i ∈ S, c d i ≤ c e i := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        exact ⟨hne.some, fun _ _ hi => absurd hi (Finset.notMem_empty _)⟩
      | @insert a S _ ih =>
        obtain ⟨dS, hdS⟩ := ih
        have hmin_a : ∃ da : D, ∀ e : D, c da a ≤ c e a := by
          let vals : Set ℕ := Set.range (fun e : D => c e a)
          have hne_v : vals.Nonempty := ⟨c hne.some a, hne.some, rfl⟩
          obtain ⟨da, hda⟩ := Nat.sInf_mem hne_v
          exact ⟨da, fun e => le_trans (le_of_eq hda) (Nat.sInf_le ⟨e, rfl⟩)⟩
        obtain ⟨da, hda⟩ := hmin_a
        obtain ⟨f, hf⟩ := hpair dS da
        refine ⟨f, fun e i hi => ?_⟩
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · exact le_trans (hf i).2 (hda e)
        · exact le_trans (hf i).1 (hdS e i hi)
    obtain ⟨d, hd⟩ := hfin Finset.univ
    exact ⟨d, fun e i => hd e i (Finset.mem_univ i)⟩
