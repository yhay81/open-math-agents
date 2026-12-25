import OMAStatements.S_mo_238448
import Mathlib

open OMA.S_mo_238448

theorem OMA.solution : type_of% @OMA.S_mo_238448.main := by
  intro n m k hk s t hst
  have h0k : 0 < k := by omega
  have h1k : 1 < k := by omega
  have h2k : 2 < k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro e f h
    have h0 := congrFun h ⟨0, h0k⟩
    have h1 := congrFun h ⟨1, h1k⟩
    have h2 := congrFun h ⟨2, h2k⟩
    simp only [coord, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega,
      show ¬ (2 : ℕ) = 0 by omega, show ¬ (2 : ℕ) = 1 by omega,
      Sum.inl.injEq, Sum.inr.injEq] at h0 h1 h2
    cases e with
    | inl ei =>
      cases f with
      | inl fi =>
        simp only [first, second, Prod.mk.injEq] at h0 h1
        exact congrArg Sum.inl (Prod.ext h0.1 (Fin.ext h0.2))
      | inr fi =>
        simp only [first, second, Prod.mk.injEq] at h0 h1
        omega
    | inr ei =>
      cases f with
      | inl fi =>
        simp only [first, second, Prod.mk.injEq] at h0 h1
        omega
      | inr fi =>
        simp only [third, Sum.inr.injEq] at h2
        exact congrArg Sum.inr h2
  · simp [Edge]; ring
  · constructor
    · rintro ⟨g, hg⟩
      have hfin3 : ∀ x : Fin 3, x ≠ x + 1 ∧ x ≠ x + 2 ∧ x + 1 ≠ x ∧ x + 2 ≠ x ∧ x + 1 ≠ x + 2 ∧ x + 2 ≠ x + 1 := by decide
      refine ⟨fun e =>
        match e with
        | .inl (v, _) => g v
        | .inr (v, _, false) => g v + 1
        | .inr (v, _, true) => g v + 2, ?_⟩
      intro e f hef ⟨j, hj⟩
      by_cases hj0 : j.val = 0
      · simp only [coord, hj0, ↓reduceIte, Sum.inl.injEq] at hj
        cases e with
        | inl ei =>
          cases f with
          | inl fi =>
            simp only [first, Prod.mk.injEq] at hj
            exact absurd (congrArg Sum.inl (Prod.ext hj.1 (Fin.ext hj.2))) hef
          | inr fi =>
            simp only [first, Prod.mk.injEq] at hj
            rcases fi with ⟨fv, fm, fb⟩
            cases fb <;> (dsimp only; rw [hj.1]; first | exact (hfin3 _).1 | exact (hfin3 _).2.1)
        | inr ei =>
          cases f with
          | inl fi =>
            simp only [first, Prod.mk.injEq] at hj
            rcases ei with ⟨ev, em, eb⟩
            cases eb <;> (dsimp only; rw [← hj.1]; first | exact (hfin3 _).2.2.1 | exact (hfin3 _).2.2.2.1)
          | inr fi =>
            simp only [first, Prod.mk.injEq] at hj
            rcases ei with ⟨ev, em, eb⟩; rcases fi with ⟨fv, fm, fb⟩
            simp only at hj
            have hne : eb ≠ fb := fun hb =>
              hef (congrArg Sum.inr (Prod.ext hj.1 (Prod.ext (Fin.ext (Nat.succ.inj hj.2)) hb)))
            cases eb <;> cases fb
            · exact absurd rfl hne
            · dsimp only; rw [hj.1]; exact (hfin3 _).2.2.2.2.1
            · dsimp only; rw [hj.1]; exact (hfin3 _).2.2.2.2.2
            · exact absurd rfl hne
      · by_cases hj1 : j.val = 1
        · simp only [coord, hj1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Sum.inl.injEq] at hj
          cases e with
          | inl ei =>
            cases f with
            | inl fi =>
              simp only [second, Prod.mk.injEq] at hj
              exact absurd (congrArg Sum.inl (Prod.ext hj.1 (Fin.ext hj.2))) hef
            | inr fi =>
              simp only [second, Prod.mk.injEq] at hj
              rcases fi with ⟨fv, fm, fb⟩
              cases fb <;> (dsimp only; rw [hj.1]; first | exact (hfin3 _).1 | exact (hfin3 _).2.1)
          | inr ei =>
            cases f with
            | inl fi =>
              simp only [second, Prod.mk.injEq] at hj
              rcases ei with ⟨ev, em, eb⟩
              cases eb <;> (dsimp only; rw [← hj.1]; first | exact (hfin3 _).2.2.1 | exact (hfin3 _).2.2.2.1)
            | inr fi =>
              simp only [second, Prod.mk.injEq] at hj
              rcases ei with ⟨ev, em, eb⟩; rcases fi with ⟨fv, fm, fb⟩
              simp only at hj
              have hne : eb ≠ fb := fun hb =>
                hef (congrArg Sum.inr (Prod.ext hj.1 (Prod.ext (Fin.ext hj.2) hb)))
              cases eb <;> cases fb
              · exact absurd rfl hne
              · dsimp only; rw [hj.1]; exact (hfin3 _).2.2.2.2.1
              · dsimp only; rw [hj.1]; exact (hfin3 _).2.2.2.2.2
              · exact absurd rfl hne
        · by_cases hj2 : j.val = 2
          · simp only [coord, hj2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
              ↓reduceIte, Sum.inr.injEq] at hj
            cases e with
            | inl ei =>
              cases f with
              | inl fi =>
                dsimp only [third] at hj
                by_cases ha : ∃ h1 : ei.2.val < m, ei.1 = s ⟨ei.2.val, h1⟩ ∨ ei.1 = t ⟨ei.2.val, h1⟩
                · rcases ha with ⟨h1, h2⟩
                  by_cases hb : ∃ h3 : fi.2.val < m, fi.1 = s ⟨fi.2.val, h3⟩ ∨ fi.1 = t ⟨fi.2.val, h3⟩
                  · rcases hb with ⟨h3, h4⟩
                    have hL : (if h : ei.2.val < m then
                        if ei.1 = s ⟨ei.2.val, h⟩ ∨ ei.1 = t ⟨ei.2.val, h⟩ then
                          Sum.inl ⟨ei.2.val, h⟩ else Sum.inr (Sum.inl ei)
                        else Sum.inr (Sum.inl ei) : Fin m ⊕ Edge n m) = Sum.inl ⟨ei.2.val, h1⟩ := by simp [h1, h2]
                    have hR : (if h : fi.2.val < m then
                        if fi.1 = s ⟨fi.2.val, h⟩ ∨ fi.1 = t ⟨fi.2.val, h⟩ then
                          Sum.inl ⟨fi.2.val, h⟩ else Sum.inr (Sum.inl fi)
                        else Sum.inr (Sum.inl fi) : Fin m ⊕ Edge n m) = Sum.inl ⟨fi.2.val, h3⟩ := by simp [h3, h4]
                    rw [hL, hR] at hj
                    simp only [Sum.inl.injEq] at hj
                    have hfi_eq : fi.2 = ei.2 := Fin.ext (congrArg Fin.val hj).symm
                    have hne_v : ei.1 ≠ fi.1 := fun hv =>
                      hef (congrArg Sum.inl (Prod.ext hv hfi_eq.symm))
                    rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
                    · have : ei.1 = fi.1 := by rw [h2, h4]; congr 1
                      exact absurd this hne_v
                    · dsimp only; rw [h2, h4]; rw [show (⟨↑fi.2, h3⟩ : Fin m) = ⟨↑ei.2, h1⟩ from
                        Fin.ext (congrArg Fin.val hj).symm]; exact hg ⟨↑ei.2, h1⟩
                    · dsimp only; rw [h2, h4]; rw [show (⟨↑fi.2, h3⟩ : Fin m) = ⟨↑ei.2, h1⟩ from
                        Fin.ext (congrArg Fin.val hj).symm]; exact (hg ⟨↑ei.2, h1⟩).symm
                    · have : ei.1 = fi.1 := by rw [h2, h4]; congr 1
                      exact absurd this hne_v
                  · push Not at hb
                    have hL : (if h : ei.2.val < m then
                        if ei.1 = s ⟨ei.2.val, h⟩ ∨ ei.1 = t ⟨ei.2.val, h⟩ then
                          Sum.inl ⟨ei.2.val, h⟩ else Sum.inr (Sum.inl ei)
                        else Sum.inr (Sum.inl ei) : Fin m ⊕ Edge n m) = Sum.inl ⟨ei.2.val, h1⟩ := by simp [h1, h2]
                    have hR : (if h : fi.2.val < m then
                        if fi.1 = s ⟨fi.2.val, h⟩ ∨ fi.1 = t ⟨fi.2.val, h⟩ then
                          Sum.inl ⟨fi.2.val, h⟩ else Sum.inr (Sum.inl fi)
                        else Sum.inr (Sum.inl fi) : Fin m ⊕ Edge n m) = Sum.inr (Sum.inl fi) := by
                      split_ifs with h3 h4
                      · rcases h4 with h4 | h4
                        · exact absurd h4 (hb h3).1
                        · exact absurd h4 (hb h3).2
                      · rfl
                      · rfl
                    rw [hL, hR] at hj; cases hj
                · push Not at ha
                  have hL : (if h : ei.2.val < m then
                      if ei.1 = s ⟨ei.2.val, h⟩ ∨ ei.1 = t ⟨ei.2.val, h⟩ then
                        Sum.inl ⟨ei.2.val, h⟩ else Sum.inr (Sum.inl ei)
                      else Sum.inr (Sum.inl ei) : Fin m ⊕ Edge n m) = Sum.inr (Sum.inl ei) := by
                    split_ifs with h1 h2
                    · rcases h2 with h2 | h2
                      · exact absurd h2 (ha h1).1
                      · exact absurd h2 (ha h1).2
                    · rfl
                    · rfl
                  by_cases hb : ∃ h3 : fi.2.val < m, fi.1 = s ⟨fi.2.val, h3⟩ ∨ fi.1 = t ⟨fi.2.val, h3⟩
                  · rcases hb with ⟨h3, h4⟩
                    have hR : (if h : fi.2.val < m then
                        if fi.1 = s ⟨fi.2.val, h⟩ ∨ fi.1 = t ⟨fi.2.val, h⟩ then
                          Sum.inl ⟨fi.2.val, h⟩ else Sum.inr (Sum.inl fi)
                        else Sum.inr (Sum.inl fi) : Fin m ⊕ Edge n m) = Sum.inl ⟨fi.2.val, h3⟩ := by simp [h3, h4]
                    rw [hL, hR] at hj; cases hj
                  · push Not at hb
                    have hR : (if h : fi.2.val < m then
                        if fi.1 = s ⟨fi.2.val, h⟩ ∨ fi.1 = t ⟨fi.2.val, h⟩ then
                          Sum.inl ⟨fi.2.val, h⟩ else Sum.inr (Sum.inl fi)
                        else Sum.inr (Sum.inl fi) : Fin m ⊕ Edge n m) = Sum.inr (Sum.inl fi) := by
                      split_ifs with h3 h4
                      · rcases h4 with h4 | h4
                        · exact absurd h4 (hb h3).1
                        · exact absurd h4 (hb h3).2
                      · rfl
                      · rfl
                    rw [hL, hR] at hj
                    exact absurd (Sum.inr.inj hj) hef
              | inr fi =>
                dsimp only [third] at hj
                split_ifs at hj <;> cases hj
            | inr ei =>
              cases f with
              | inl fi =>
                dsimp only [third] at hj
                split_ifs at hj <;> cases hj
              | inr fi =>
                simp only [third, Sum.inr.injEq] at hj
                exact absurd (congrArg Sum.inr hj) hef
          · simp only [coord, hj0, hj1, hj2, ↓reduceIte, Sum.inr.injEq] at hj
            exact absurd hj hef
    · rintro ⟨c, hc⟩
      have hconst : ∀ (v : Fin n) (i : ℕ) (hi : i < m),
          c (.inl (v, ⟨i, by omega⟩)) = c (.inl (v, ⟨i + 1, by omega⟩)) := by
        intro v i hi
        have htri : ∀ (e₁ e₂ : Edge n m), e₁ ≠ e₂ →
            (coord s t e₁ ⟨0, h0k⟩ = coord s t e₂ ⟨0, h0k⟩ ∨
             coord s t e₁ ⟨1, h1k⟩ = coord s t e₂ ⟨1, h1k⟩) → c e₁ ≠ c e₂ :=
          fun e₁ e₂ hne hor => by
            rcases hor with h0 | h1
            · exact hc e₁ e₂ hne ⟨⟨0, h0k⟩, h0⟩
            · exact hc e₁ e₂ hne ⟨⟨1, h1k⟩, h1⟩
        have h_a : c (.inl (v, ⟨i, by omega⟩)) ≠ c (.inr (v, ⟨i, hi⟩, false)) :=
          htri _ _ (by simp) (Or.inr (by simp [coord, second]))
        have h_b : c (.inl (v, ⟨i, by omega⟩)) ≠ c (.inr (v, ⟨i, hi⟩, true)) :=
          htri _ _ (by simp) (Or.inr (by simp [coord, second]))
        have h_c : c (.inl (v, ⟨i + 1, by omega⟩)) ≠ c (.inr (v, ⟨i, hi⟩, false)) :=
          htri _ _ (by simp) (Or.inl (by simp [coord, first]))
        have h_d : c (.inl (v, ⟨i + 1, by omega⟩)) ≠ c (.inr (v, ⟨i, hi⟩, true)) :=
          htri _ _ (by simp) (Or.inl (by simp [coord, first]))
        have h_tf : c (.inr (v, ⟨i, hi⟩, false)) ≠ c (.inr (v, ⟨i, hi⟩, true)) :=
          htri _ _ (by simp) (Or.inl (by simp [coord, first]))
        omega
      have hconst0 : ∀ (v : Fin n) (i : Fin (m + 1)),
          c (.inl (v, i)) = c (.inl (v, ⟨0, by omega⟩)) := by
        intro v ⟨i, hi⟩
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [← hconst v i (by omega), ih (by omega)]
      refine ⟨fun v => c (.inl (v, ⟨0, by omega⟩)), ?_⟩
      intro i
      dsimp only
      rw [← hconst0 (s i) ⟨i.val, by omega⟩, ← hconst0 (t i) ⟨i.val, by omega⟩]
      refine hc (.inl (s i, ⟨i.val, by omega⟩)) (.inl (t i, ⟨i.val, by omega⟩)) ?_
        ⟨⟨2, h2k⟩, ?_⟩
      · intro heq
        have := congrArg (fun x => match x with | .inl (v, _) => v | .inr (v, _, _) => v) heq
        exact hst i this
      · simp [coord, third, i.isLt]
