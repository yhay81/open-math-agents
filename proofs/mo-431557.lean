import OMAStatements.S_mo_431557

open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_431557.main := by
  intro R A _ _ _ _ x D hD
  classical
  constructor
  · intro hx
    obtain ⟨p, hmonic, hpeval⟩ := hx
    set d := p.natDegree
    have hpow_span : ∀ n : ℕ, x ^ n ∈ span R ((Finset.range d).image (fun i => x ^ i) : Set A) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hnd : n < d
        · exact subset_span (by simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range]; exact ⟨n, hnd, rfl⟩)
        · have hsub : x ^ d = - ∑ i ∈ Finset.range d, p.coeff i • x ^ i := by
            have he := hpeval
            rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hmonic.coeff_natDegree, map_one, one_mul] at he
            have he' : ∑ i ∈ Finset.range d, p.coeff i • x ^ i + x ^ d = 0 := by
              simpa [Algebra.smul_def] using he
            exact eq_neg_of_add_eq_zero_right he'
          have hxn : x ^ n = - ∑ i ∈ Finset.range d, p.coeff i • x ^ (i + (n - d)) := by
            calc x ^ n = x ^ d * x ^ (n - d) := by rw [← pow_add]; congr 1; omega
              _ = (- ∑ i ∈ Finset.range d, p.coeff i • x ^ i) * x ^ (n - d) := by rw [hsub]
              _ = - ∑ i ∈ Finset.range d, p.coeff i • x ^ (i + (n - d)) := by
                  rw [neg_mul, Finset.sum_mul]
                  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
                  rw [smul_mul_assoc, pow_add]
          rw [hxn]
          refine neg_mem (sum_mem fun i hi => smul_mem _ _ ?_)
          rw [Finset.mem_range] at hi
          exact ih (i + (n - d)) (by omega)
    have hfin : ∀ i : ℕ, ∃ t : Finset A, ↑t ⊆ D ∧ x ^ i ∈ span R (t : Set A) := by
      intro i
      obtain ⟨c, hc_sum⟩ := (Finsupp.mem_span_iff_linearCombination R D (x ^ i)).mp (hD i)
      refine ⟨c.support.image Subtype.val, ?_, ?_⟩
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_image] at ha
        obtain ⟨b, _, rfl⟩ := ha
        exact b.2
      · rw [← hc_sum, Finsupp.linearCombination_apply, Finsupp.sum]
        refine sum_mem fun b hb => smul_mem _ _ (subset_span ?_)
        simp only [Finset.mem_coe, Finset.mem_image]
        exact ⟨b, hb, rfl⟩
    choose tf htf_sub htf_mem using hfin
    refine ⟨(Finset.range d).biUnion tf, ?_, ?_⟩
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range] at ha
      obtain ⟨i, _, hi⟩ := ha
      exact htf_sub i hi
    · intro n
      refine (span_le.mpr ?_) (hpow_span n)
      intro y hy
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      refine span_mono ?_ (htf_mem i)
      intro a ha
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨i, hi, ha⟩
  · rintro ⟨s, _, hs⟩
    let M : ℕ → Submodule R A := fun k => span R ((Finset.range k).image (fun i => x ^ i) : Set A)
    have hM_mono : Monotone M := fun a b hab =>
      span_mono (by intro y hy; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hy ⊢; obtain ⟨i, hi, rfl⟩ := hy; exact ⟨i, lt_of_lt_of_le hi hab, rfl⟩)
    have : Module.Finite R (span R (s : Set A)) := Module.Finite.iff_fg.mpr ⟨s, rfl⟩
    let N : ℕ →o Submodule R (span R (s : Set A)) :=
      ⟨fun k => (M k).comap (span R (s : Set A)).subtype, fun a b hab => comap_mono (hM_mono hab)⟩
    obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance N
    have hxm : x ^ m ∈ M m := by
      have h1 : (⟨x ^ m, hs m⟩ : span R (s : Set A)) ∈ N (m + 1) := by
        show x ^ m ∈ M (m + 1)
        exact subset_span (by simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range]; exact ⟨m, by omega, rfl⟩)
      rw [← hm (m + 1) (by omega)] at h1
      exact h1
    have hlin : ∀ (t : Finset ℕ) (y : A), y ∈ span R (t.image (fun i => x ^ i) : Set A) →
        ∃ c : ℕ → R, y = ∑ i ∈ t, c i • x ^ i := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro y hy
        simp only [Finset.image_empty, Finset.coe_empty, span_empty, mem_bot] at hy
        exact ⟨fun _ => 0, by simp [hy]⟩
      | @insert a t hat ih =>
        intro y hy
        rw [Finset.image_insert, Finset.coe_insert, mem_span_insert] at hy
        obtain ⟨r, z, hz, rfl⟩ := hy
        obtain ⟨c, rfl⟩ := ih z hz
        refine ⟨Function.update c a r, ?_⟩
        rw [Finset.sum_insert hat, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (by rintro rfl; exact hat hi)]
    obtain ⟨c, hc⟩ := hlin (Finset.range m) (x ^ m) hxm
    let q : Polynomial R := Polynomial.X ^ m - ∑ i ∈ Finset.range m, Polynomial.C (c i) * Polynomial.X ^ i
    refine ⟨q, ?_, ?_⟩
    · rcases subsingleton_or_nontrivial R with hsub | hnt
      · exact Subsingleton.elim q.leadingCoeff 1
      · have hdeg : (∑ i ∈ Finset.range m, Polynomial.C (c i) * Polynomial.X ^ i).degree < (Polynomial.X ^ m : Polynomial R).degree := by
          rw [Polynomial.degree_X_pow]
          refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
          exact (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i hi => by
            rw [Finset.mem_range] at hi
            calc (Polynomial.C (c i) * Polynomial.X ^ i).degree
                ≤ (Polynomial.C (c i)).degree + (Polynomial.X ^ i : Polynomial R).degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + (i : WithBot ℕ) := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le i)
              _ = (i : WithBot ℕ) := zero_add _
              _ < (m : WithBot ℕ) := WithBot.coe_lt_coe.mpr hi
        exact (Polynomial.monic_X_pow m).sub_of_left hdeg
    · simp only [q, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rw [hc]
      simp [Algebra.smul_def]
