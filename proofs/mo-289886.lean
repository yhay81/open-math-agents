import OMAStatements.S_mo_289886
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289886.main := by
  intro R _ n
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun k ↦ if k = 0 then 1 else 0, ?_⟩
    simp
  · intro i t
    rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same (α := fun _ ↦ R), zero_add]
    congr 1; ext k; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ R) i 0 t k
  · intro i s
    constructor
    · rintro ⟨t, rfl, _⟩; exact Fin.insertNth_apply_same (α := fun _ ↦ R) i 0 t
    · intro h0
      refine ⟨i.removeNth s, ?_, ?_⟩
      · exact Fin.insertNth_self_removeNth i s |> fun h ↦ by rwa [h0] at h
      · rw [Fin.sum_univ_succAbove s i, h0, zero_add]
        rfl
  · intro i j t hij
    funext k
    by_cases hk1 : k = i.castSucc
    · rw [hk1]
      have hne : i.castSucc ≠ j.succ := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hne
      have hlt : k' = i := by
        apply Fin.ext
        have hv := congrArg Fin.val hk'
        by_cases hc : k'.castSucc < j.succ
        · rw [Fin.succAbove_of_castSucc_lt _ _ hc] at hv; simpa using hv
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hc)] at hv
          have hc' : j.val + 1 ≤ k'.val := Fin.le_def.mp (not_lt.mp hc)
          have hv' : k'.val + 1 = i.val := by simpa using hv
          omega
      calc Fin.insertNth (α := fun _ ↦ R) j.succ 0 (Fin.insertNth (α := fun _ ↦ R) i 0 t) i.castSucc
          = Fin.insertNth (α := fun _ ↦ R) j.succ 0 (Fin.insertNth (α := fun _ ↦ R) i 0 t) (j.succ.succAbove k') := by
              rw [hk']
        _ = Fin.insertNth (α := fun _ ↦ R) i 0 t k' :=
              Fin.insertNth_apply_succAbove (α := fun _ ↦ R) j.succ 0 _ k'
        _ = 0 := by rw [hlt]; exact Fin.insertNth_apply_same (α := fun _ ↦ R) i 0 t
        _ = Fin.insertNth (α := fun _ ↦ R) i.castSucc 0 (Fin.insertNth (α := fun _ ↦ R) j 0 t) i.castSucc :=
              (Fin.insertNth_apply_same (α := fun _ ↦ R) i.castSucc 0 _).symm
    · by_cases hk2 : k = j.succ
      · rw [hk2]
        obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq (show j.succ ≠ i.castSucc from fun h ↦ hk1 (hk2.trans h))
        have hkeq : k' = j := by
          apply Fin.ext
          have hv := congrArg Fin.val hk'
          by_cases hc : k'.castSucc < i.castSucc
          · rw [Fin.succAbove_of_castSucc_lt _ _ hc] at hv
            have hc' : k'.val < i.val := Fin.lt_def.mp hc
            have hv' : k'.val = j.val + 1 := by simpa using hv
            omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hc)] at hv
            have hv' : k'.val + 1 = j.val + 1 := by simpa using hv
            omega
        calc Fin.insertNth (α := fun _ ↦ R) j.succ 0 (Fin.insertNth (α := fun _ ↦ R) i 0 t) j.succ
            = 0 := Fin.insertNth_apply_same (α := fun _ ↦ R) j.succ 0 _
          _ = Fin.insertNth (α := fun _ ↦ R) j 0 t k' := by
                rw [hkeq]; exact (Fin.insertNth_apply_same (α := fun _ ↦ R) j 0 t).symm
          _ = Fin.insertNth (α := fun _ ↦ R) i.castSucc 0 (Fin.insertNth (α := fun _ ↦ R) j 0 t) (i.castSucc.succAbove k') :=
                (Fin.insertNth_apply_succAbove (α := fun _ ↦ R) i.castSucc 0 _ k').symm
          _ = Fin.insertNth (α := fun _ ↦ R) i.castSucc 0 (Fin.insertNth (α := fun _ ↦ R) j 0 t) j.succ := by
                rw [hk']
      · obtain ⟨k1, hk1eq⟩ := Fin.exists_succAbove_eq hk2
        obtain ⟨k2, hk2eq⟩ := Fin.exists_succAbove_eq hk1
        have h1ne : k1 ≠ i := by
          intro h; subst h; apply hk1
          rw [← hk1eq, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))]
        obtain ⟨m1, hm1⟩ := Fin.exists_succAbove_eq h1ne
        have hrev : k2 = j.succAbove m1 := by
          apply i.castSucc.succAbove_right_injective
          rw [hk2eq, ← hk1eq, ← hm1]
          have hv1 : (j.succ.succAbove (i.succAbove m1)).val =
              (i.castSucc.succAbove (j.succAbove m1)).val := by
            by_cases ha : m1.val < i.val
            · have ha' : m1.val < j.val := lt_of_lt_of_le ha hij
              simp [Fin.succAbove, Fin.lt_def, ha, ha',
                show m1.val < j.val + 1 by omega]
            · by_cases hb : m1.val < j.val
              · simp [Fin.succAbove, Fin.lt_def, ha, hb,
                  show m1.val + 1 < j.val + 1 by omega, show i.val ≤ m1.val + 1 by omega]
              · simp [Fin.succAbove, Fin.lt_def, ha, hb,
                  show ¬ (m1.val + 1 < j.val + 1) by omega, show ¬ (m1.val + 1 < i.val) by omega]
          exact Fin.ext hv1
        calc Fin.insertNth (α := fun _ ↦ R) j.succ 0 (Fin.insertNth (α := fun _ ↦ R) i 0 t) k
            = Fin.insertNth (α := fun _ ↦ R) j.succ 0 (Fin.insertNth (α := fun _ ↦ R) i 0 t) (j.succ.succAbove k1) := by
                rw [hk1eq]
          _ = Fin.insertNth (α := fun _ ↦ R) i 0 t k1 :=
                Fin.insertNth_apply_succAbove (α := fun _ ↦ R) j.succ 0 _ k1
          _ = Fin.insertNth (α := fun _ ↦ R) i 0 t (i.succAbove m1) := by rw [hm1]
          _ = t m1 := Fin.insertNth_apply_succAbove (α := fun _ ↦ R) i 0 t m1
          _ = Fin.insertNth (α := fun _ ↦ R) j 0 t (j.succAbove m1) :=
                (Fin.insertNth_apply_succAbove (α := fun _ ↦ R) j 0 t m1).symm
          _ = Fin.insertNth (α := fun _ ↦ R) j 0 t k2 := by rw [hrev]
          _ = Fin.insertNth (α := fun _ ↦ R) i.castSucc 0 (Fin.insertNth (α := fun _ ↦ R) j 0 t) (i.castSucc.succAbove k2) :=
                (Fin.insertNth_apply_succAbove (α := fun _ ↦ R) i.castSucc 0 _ k2).symm
          _ = Fin.insertNth (α := fun _ ↦ R) i.castSucc 0 (Fin.insertNth (α := fun _ ↦ R) j 0 t) k := by
                rw [hk2eq]
