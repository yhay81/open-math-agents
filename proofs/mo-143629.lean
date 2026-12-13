import OMAStatements.S_mo_143629

open OMA.S_mo_143629

namespace OMA.P_mo_143629

private lemma mem_baseLang_iff (u : List Bool) :
    u ∈ baseLang ↔ u = [true, false] ∨ u = [false, false] := by
  rfl

private lemma flatten_prop (L : List (List Bool)) (hL : ∀ u ∈ L, u ∈ baseLang) :
    Even L.flatten.length ∧
      ∀ (k : ℕ) (h : 2 * k + 1 < L.flatten.length), L.flatten[2 * k + 1] = false := by
  induction L with
  | nil =>
    refine ⟨⟨0, rfl⟩, ?_⟩
    intro k h
    simp at h
  | cons u rest ih =>
    have hu : u ∈ baseLang := hL u (by simp)
    have hrest : ∀ v ∈ rest, v ∈ baseLang := fun v hv => hL v (by simp [hv])
    obtain ⟨heven, hidx⟩ := ih hrest
    rcases (mem_baseLang_iff u).mp hu with rfl | rfl
    · refine ⟨?_, ?_⟩
      · obtain ⟨m, hm⟩ := heven
        refine ⟨m + 1, ?_⟩
        simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
        omega
      · intro k hk
        cases k with
        | zero =>
          simp [List.flatten_cons]
        | succ k' =>
          have hk' : 2 * k' + 1 < rest.flatten.length := by
            simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil] at hk
            omega
          have hget : ([true, false] ++ rest.flatten)[2 * (k' + 1) + 1] =
              rest.flatten[2 * k' + 1] := by
            have h2 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
            simp [List.getElem_cons_succ, h2]
          simpa [List.flatten_cons] using hget.trans (hidx k' hk')
    · refine ⟨?_, ?_⟩
      · obtain ⟨m, hm⟩ := heven
        refine ⟨m + 1, ?_⟩
        simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
        omega
      · intro k hk
        cases k with
        | zero =>
          simp [List.flatten_cons]
        | succ k' =>
          have hk' : 2 * k' + 1 < rest.flatten.length := by
            simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil] at hk
            omega
          have hget : ([false, false] ++ rest.flatten)[2 * (k' + 1) + 1] =
              rest.flatten[2 * k' + 1] := by
            have h2 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
            simp [List.getElem_cons_succ, h2]
          simpa [List.flatten_cons] using hget.trans (hidx k' hk')

private lemma exists_blocks :
    ∀ n : ℕ, ∀ w : List Bool, w.length = 2 * n →
      (∀ (k : ℕ) (h : 2 * k + 1 < w.length), w[2 * k + 1] = false) →
      ∃ L : List (List Bool), w = L.flatten ∧ ∀ u ∈ L, u ∈ baseLang
  | 0, w, hlen, _ => by
    cases w with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons _ _ => simp at hlen
  | n + 1, w, hlen, hidx => by
    match w with
    | [] => simp at hlen
    | [a] => simp at hlen; omega
    | a :: b :: rest =>
      have hb : b = false := hidx 0 (by simp)
      subst hb
      have hrest_len : rest.length = 2 * n := by
        simp only [List.length_cons] at hlen
        omega
      have hrest_idx : ∀ (k : ℕ) (h : 2 * k + 1 < rest.length), rest[2 * k + 1] = false := by
        intro k hk
        have h' : 2 * (k + 1) + 1 < (a :: false :: rest).length := by
          simp only [List.length_cons]
          omega
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        simpa [List.getElem_cons_succ, h2] using hidx (k + 1) h'
      obtain ⟨L, hLflat, hLmem⟩ := exists_blocks n rest hrest_len hrest_idx
      refine ⟨[a, false] :: L, ?_, ?_⟩
      · simp [List.flatten_cons, hLflat]
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · cases a
          · exact Or.inr rfl
          · exact Or.inl rfl
        · exact hLmem u hu

end OMA.P_mo_143629

theorem OMA.solution : type_of% @OMA.S_mo_143629.main := by
  intro w
  constructor
  · intro hw
    rw [R0, Language.mem_kstar] at hw
    obtain ⟨L, rfl, hL⟩ := hw
    exact OMA.P_mo_143629.flatten_prop L hL
  · rintro ⟨⟨n, hn⟩, hidx⟩
    rw [R0, Language.mem_kstar]
    have hlen : w.length = 2 * n := by omega
    exact OMA.P_mo_143629.exists_blocks n w hlen hidx
