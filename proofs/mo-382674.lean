import OMAStatements.S_mo_382674

open OMA.S_mo_382674

private def mdeg {ι : Type} (T : Multiset (ℕ × ι)) : ℕ := (T.map Prod.fst).sum

private lemma mdeg_cons {ι : Type} (x : ℕ × ι) (T : Multiset (ℕ × ι)) :
    mdeg (x ::ₘ T) = x.1 + mdeg T := by
  simp [mdeg]

private lemma mdeg_add {ι : Type} (S T : Multiset (ℕ × ι)) :
    mdeg (S + T) = mdeg S + mdeg T := by
  simp [mdeg]

theorem OMA.solution : type_of% @OMA.S_mo_382674.main := by
  intro ι B R _ _ _ _ _ g Dv pair m N N' hDiv hTRR hDE hU hTRR' hDE' hU' hprim β T
  have hmain : ∀ d : ℕ, ∀ T : Multiset (ℕ × ι), mdeg T = d → ∀ β : B, N β T = N' β T := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ihd =>
      have hinner : ∀ c : ℕ, ∀ T : Multiset (ℕ × ι), mdeg T = d → 3 - Multiset.card T = c →
          ∀ β : B, N β T = N' β T := by
        intro c
        induction c using Nat.strongRecOn with
        | ind c ihc =>
          intro T hd hc β
          by_cases hcard : 3 ≤ Multiset.card T
          · by_cases hd0 : d = 0
            · apply hprim β T hcard
              intro x hx
              have hle : x.1 ≤ mdeg T :=
                Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x.1 (Multiset.mem_map_of_mem _ hx)
              omega
            · have hex : ∃ x ∈ T, x.1 ≠ 0 := by
                by_contra hall
                push_neg at hall
                have hzero : mdeg T = 0 := by
                  unfold mdeg
                  rw [Multiset.sum_eq_zero]
                  intro v hv
                  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hv
                  exact hall x hx
                omega
              obtain ⟨⟨k', a⟩, hmem1, hk'ne⟩ := hex
              obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'ne
              let T1 : Multiset (ℕ × ι) := T.erase (k + 1, a)
              have hT1 : T = (k + 1, a) ::ₘ T1 := (Multiset.cons_erase hmem1).symm
              have hcard1 : 2 ≤ Multiset.card T1 := by
                have := congrArg Multiset.card hT1
                simp only [Multiset.card_cons] at this
                omega
              have hne1 : T1 ≠ 0 := by
                intro h0; rw [h0, Multiset.card_zero] at hcard1; omega
              obtain ⟨⟨l, b⟩, hmem2⟩ := Multiset.exists_mem_of_ne_zero hne1
              let T2 : Multiset (ℕ × ι) := T1.erase (l, b)
              have hT2 : T1 = (l, b) ::ₘ T2 := (Multiset.cons_erase hmem2).symm
              have hcard2 : 1 ≤ Multiset.card T2 := by
                have := congrArg Multiset.card hT2
                simp only [Multiset.card_cons] at this
                omega
              have hne2 : T2 ≠ 0 := by
                intro h0; rw [h0, Multiset.card_zero] at hcard2; omega
              obtain ⟨⟨n, c0⟩, hmem3⟩ := Multiset.exists_mem_of_ne_zero hne2
              let S : Multiset (ℕ × ι) := T2.erase (n, c0)
              have hS : T2 = (n, c0) ::ₘ S := (Multiset.cons_erase hmem3).symm
              have hT_eq : T = (k + 1, a) ::ₘ (l, b) ::ₘ (n, c0) ::ₘ S := by
                rw [hT1, hT2, hS]
              have hd_eq : k + 1 + l + n + mdeg S = d := by
                have := congrArg mdeg hT_eq
                simp only [mdeg_cons] at this
                omega
              rw [hT_eq, hTRR, hTRR']
              refine Finset.sum_congr rfl fun p _ => ?_
              congr 1
              refine Multiset.map_congr rfl fun q hq => ?_
              have hq_eq : q.1 + q.2 = S := Multiset.mem_antidiagonal.mp hq
              have hq_deg : mdeg q.1 + mdeg q.2 = mdeg S := by
                rw [← mdeg_add, hq_eq]
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
              have h1 : N p.1 ((k, a) ::ₘ (0, μ) ::ₘ q.1) = N' p.1 ((k, a) ::ₘ (0, μ) ::ₘ q.1) := by
                apply ihd (mdeg ((k, a) ::ₘ (0, μ) ::ₘ q.1))
                · simp only [mdeg_cons]; omega
                · rfl
              have h2 : N p.2 ((0, ν) ::ₘ (l, b) ::ₘ (n, c0) ::ₘ q.2) =
                  N' p.2 ((0, ν) ::ₘ (l, b) ::ₘ (n, c0) ::ₘ q.2) := by
                apply ihd (mdeg ((0, ν) ::ₘ (l, b) ::ₘ (n, c0) ::ₘ q.2))
                · simp only [mdeg_cons]; omega
                · rfl
              rw [h1, h2]
          · have hlt : Multiset.card T < 3 := Nat.lt_of_not_ge hcard
            by_cases hβ : β = 0
            · subst hβ; rw [hU T hlt, hU' T hlt]
            · obtain ⟨D, hD, hpair⟩ := hDiv β hβ
              have heqL := hDE D hD β T (Or.inl hβ)
              have heqR := hDE' D hD β T (Or.inl hβ)
              have hLHS : N β ((0, D) ::ₘ T) = N' β ((0, D) ::ₘ T) := by
                apply ihc (3 - Multiset.card ((0, D) ::ₘ T))
                · simp only [Multiset.card_cons]; omega
                · simp only [mdeg_cons]; omega
                · rfl
              have hcorr :
                  (T.map (fun x => if x.1 = 0 then (0 : R)
                    else ∑ c₁ : ι, m D x.2 c₁ * N β ((x.1 - 1, c₁) ::ₘ T.erase x))).sum =
                  (T.map (fun x => if x.1 = 0 then (0 : R)
                    else ∑ c₁ : ι, m D x.2 c₁ * N' β ((x.1 - 1, c₁) ::ₘ T.erase x))).sum := by
                congr 1
                refine Multiset.map_congr rfl fun x hx => ?_
                by_cases hx0 : x.1 = 0
                · simp [hx0]
                · simp only [hx0, ↓reduceIte]
                  refine Finset.sum_congr rfl fun c₁ _ => ?_
                  congr 1
                  have hsplit : mdeg T = x.1 + mdeg (T.erase x) := by
                    have := congrArg mdeg (Multiset.cons_erase hx)
                    simp only [mdeg_cons] at this
                    exact this.symm
                  apply ihd (mdeg ((x.1 - 1, c₁) ::ₘ T.erase x))
                  · simp only [mdeg_cons]; omega
                  · rfl
              have hmul : pair D β * N β T = pair D β * N' β T := by
                have htot : pair D β * N β T +
                    (T.map (fun x => if x.1 = 0 then (0 : R)
                      else ∑ c₁ : ι, m D x.2 c₁ * N β ((x.1 - 1, c₁) ::ₘ T.erase x))).sum =
                  pair D β * N' β T +
                    (T.map (fun x => if x.1 = 0 then (0 : R)
                      else ∑ c₁ : ι, m D x.2 c₁ * N' β ((x.1 - 1, c₁) ::ₘ T.erase x))).sum := by
                  rw [← heqL, ← heqR, hLHS]
                rw [hcorr] at htot
                exact add_right_cancel htot
              exact mul_left_cancel₀ hpair hmul
      intro T hd β
      exact hinner (3 - Multiset.card T) T hd rfl β
  exact hmain (mdeg T) T rfl β
