import OMAStatements.S_mo_184476
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184476.main := by
  intro N hN
  have hrec : ∀ n : ℕ, 0 < n →
      (N ∣ n → OMA.S_mo_184476.sigma1Prime N n + N * OMA.S_mo_184476.sigma1 (n / N) = OMA.S_mo_184476.sigma1 n) ∧
      (¬ N ∣ n → OMA.S_mo_184476.sigma1Prime N n = OMA.S_mo_184476.sigma1 n) := by
    intro n hn
    constructor
    · intro hdiv
      rcases hdiv with ⟨m, rfl⟩
      have hm_pos : 0 < m := Nat.pos_of_mul_pos_left hn
      have hdiv_eq : N * m / N = m := Nat.mul_div_cancel_left m hN.pos
      rw [hdiv_eq]
      unfold OMA.S_mo_184476.sigma1Prime OMA.S_mo_184476.sigma1
      have hpart := Finset.sum_filter_add_sum_filter_not (N * m).divisors (fun d ↦ Nat.Coprime d N) (fun d ↦ d)
      rw [← hpart]
      congr 1
      have hfilt : (N * m).divisors.filter (fun d ↦ ¬ Nat.Coprime d N) =
          m.divisors.image (fun d ↦ N * d) := by
        ext x
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, ne_eq]
        constructor
        · rintro ⟨⟨hxdiv, hNm0⟩, hnc⟩
          have hNx : N ∣ x := by
            change ¬ Nat.Coprime x N at hnc
            rw [Nat.coprime_comm, hN.coprime_iff_not_dvd] at hnc
            push Not at hnc
            exact hnc
          rcases hNx with ⟨d, rfl⟩
          refine ⟨d, ⟨?_, hm_pos.ne'⟩, rfl⟩
          exact (Nat.mul_dvd_mul_iff_left hN.pos).mp hxdiv
        · rintro ⟨d, ⟨hddiv, _⟩, rfl⟩
          refine ⟨⟨Nat.mul_dvd_mul_left N hddiv, (Nat.mul_pos hN.pos hm_pos).ne'⟩, ?_⟩
          change ¬ Nat.Coprime (N * d) N
          rw [Nat.coprime_comm, hN.coprime_iff_not_dvd]
          push Not
          exact dvd_mul_right N d
      rw [hfilt, Finset.sum_image]
      · rw [Finset.mul_sum]
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hN.pos hab
    · intro hndiv
      unfold OMA.S_mo_184476.sigma1Prime OMA.S_mo_184476.sigma1
      rw [Finset.filter_true_of_mem]
      intro d hd
      rw [Nat.coprime_comm, hN.coprime_iff_not_dvd]
      intro hNd
      exact hndiv (hNd.trans (Nat.dvd_of_mem_divisors hd))
  refine ⟨hrec, ?_, ?_, ?_⟩
  · intro k
    unfold OMA.S_mo_184476.sigma1Prime
    have hfilt : (N ^ k).divisors.filter (fun d ↦ Nat.Coprime d N) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd, _⟩, hcop⟩
        rw [Nat.dvd_prime_pow hN] at hd
        rcases hd with ⟨j, _, rfl⟩
        cases j with
        | zero => simp
        | succ j' =>
          have : N ∣ N ^ (j' + 1) := dvd_pow_self N (Nat.succ_ne_zero j')
          have h1 : N ∣ 1 := by
            rw [← hcop.gcd_eq_one]
            exact Nat.dvd_gcd this dvd_rfl
          exact False.elim (hN.not_dvd_one h1)
      · rintro rfl
        exact ⟨⟨one_dvd _, pow_ne_zero k hN.ne_zero⟩, Nat.coprime_one_left N⟩
    rw [hfilt, Finset.sum_singleton]
  · intro m n hmn
    unfold OMA.S_mo_184476.sigma1Prime
    by_cases hm : m = 0
    · subst hm
      have hn1 : n = 1 := by simpa using hmn
      subst hn1
      simp
    by_cases hn : n = 0
    · subst hn
      have hm1 : m = 1 := by simpa using hmn
      subst hm1
      simp
    have hprod : ((m * n).divisors.filter (fun d ↦ Nat.Coprime d N)) =
        ((m.divisors.filter (fun d ↦ Nat.Coprime d N)) ×ˢ
          (n.divisors.filter (fun d ↦ Nat.Coprime d N))).image (fun p ↦ p.1 * p.2) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨⟨hd, _⟩, hcop⟩
        refine ⟨d.gcd m, d.gcd n, ⟨⟨⟨Nat.gcd_dvd_right d m, hm⟩,
          hcop.coprime_dvd_left (Nat.gcd_dvd_left d m)⟩,
          ⟨⟨Nat.gcd_dvd_right d n, hn⟩,
          hcop.coprime_dvd_left (Nat.gcd_dvd_left d n)⟩⟩, ?_⟩
        have hg_pos : 0 < d.gcd m := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hm)
        have hcop_div : Nat.Coprime (d / d.gcd m) (m / d.gcd m) := Nat.coprime_div_gcd_div_gcd hg_pos
        have hd_eq : d = d.gcd m * (d / d.gcd m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)).symm
        have hm_eq : m = d.gcd m * (m / d.gcd m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)).symm
        have hd1_dvd : d / d.gcd m ∣ m / d.gcd m * n := by
          apply (Nat.mul_dvd_mul_iff_left hg_pos).mp
          rw [← hd_eq, ← mul_assoc, ← hm_eq]
          exact hd
        have hd1_n : d / d.gcd m ∣ n := hcop_div.dvd_of_dvd_mul_left hd1_dvd
        have hd1_g : d / d.gcd m ∣ d.gcd n := Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m)) hd1_n
        have hle1 : d ∣ d.gcd m * d.gcd n :=
          calc d = d.gcd m * (d / d.gcd m) := hd_eq
            _ ∣ d.gcd m * d.gcd n := Nat.mul_dvd_mul_left (d.gcd m) hd1_g
        have hcop_g : Nat.Coprime (d.gcd m) (d.gcd n) :=
          (hmn.coprime_dvd_left (Nat.gcd_dvd_right d m)).coprime_dvd_right (Nat.gcd_dvd_right d n)
        have hle2 : d.gcd m * d.gcd n ∣ d :=
          hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
        exact Nat.dvd_antisymm hle2 hle1
      · rintro ⟨a, b, ⟨⟨⟨ha, _⟩, hca⟩, ⟨⟨hb, _⟩, hcb⟩⟩, rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul ha hb, mul_ne_zero hm hn⟩, hca.mul_left hcb⟩
    rw [hprod, Finset.sum_image]
    · rw [Finset.sum_product]
      calc ∑ x ∈ m.divisors.filter (fun d ↦ Nat.Coprime d N),
              ∑ y ∈ n.divisors.filter (fun d ↦ Nat.Coprime d N), x * y
          = ∑ x ∈ m.divisors.filter (fun d ↦ Nat.Coprime d N),
              x * ∑ y ∈ n.divisors.filter (fun d ↦ Nat.Coprime d N), y :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ x ∈ m.divisors.filter (fun d ↦ Nat.Coprime d N), x) *
              ∑ y ∈ n.divisors.filter (fun d ↦ Nat.Coprime d N), y :=
            (Finset.sum_mul _ _ _).symm
    · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at h1 h2
      have h1a : a1 ∣ m := h1.1.1.1
      have h1b : b1 ∣ n := h1.2.1.1
      have h2a : a2 ∣ m := h2.1.1.1
      have h2b : b2 ∣ n := h2.2.1.1
      have ha_eq : a1 = a2 := Nat.dvd_antisymm
        ((Nat.Coprime.dvd_of_dvd_mul_right ((hmn.coprime_dvd_left h1a).coprime_dvd_right h2b)) (heq ▸ dvd_mul_right a1 b1))
        ((Nat.Coprime.dvd_of_dvd_mul_right ((hmn.coprime_dvd_left h2a).coprime_dvd_right h1b)) (heq.symm ▸ dvd_mul_right a2 b2))
      have ha1_pos : 0 < a1 := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h1.1.1)
      have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_left ha1_pos (ha_eq ▸ heq)
      exact Prod.ext ha_eq hb_eq
  · intro q hq
    have hsigma_le : ∀ m : ℕ, (OMA.S_mo_184476.sigma1 m : ℝ) ≤ (m : ℝ) ^ 2 := by
      intro m
      unfold OMA.S_mo_184476.sigma1
      have hnat : ∑ d ∈ m.divisors, d ≤ m ^ 2 := by
        calc ∑ d ∈ m.divisors, d
            ≤ ∑ _d ∈ m.divisors, m := Finset.sum_le_sum fun d hd ↦
                Nat.le_of_dvd (by
                  by_contra h0
                  have hm0 : m = 0 := by omega
                  subst hm0
                  simp at hd) (Nat.dvd_of_mem_divisors hd)
          _ = m.divisors.card * m := by simp [Finset.sum_const]
          _ ≤ m * m := by
                apply Nat.mul_le_mul_right
                calc m.divisors.card
                    ≤ (Finset.Icc 1 m).card := Finset.card_le_card fun d hd ↦ by
                        rw [Finset.mem_Icc]
                        have hpos : 0 < d := Nat.pos_of_mem_divisors hd
                        have hm0 : m ≠ 0 := (Nat.mem_divisors.mp hd).2
                        exact ⟨hpos, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd)⟩
                  _ = m := by simp
          _ = m ^ 2 := (sq m).symm
      exact_mod_cast hnat
    have hsum_s1 : Summable (fun n : ℕ ↦ (OMA.S_mo_184476.sigma1 (n + 1) : ℂ) * q ^ (n + 1)) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2) * ‖q‖ ^ (n + 1)) ?_ ?_
      · have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2) * ‖q‖ ^ n) :=
          summable_pow_mul_geometric_of_norm_lt_one 2 (by simpa [abs_of_nonneg (norm_nonneg q)] using hq)
        exact hbase.comp_injective Nat.succ_injective
      · intro n
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (hsigma_le (n + 1)) (pow_nonneg (norm_nonneg q) _)
    have hsum_s1p : Summable (fun n : ℕ ↦ (OMA.S_mo_184476.sigma1Prime N (n + 1) : ℂ) * q ^ (n + 1)) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖(OMA.S_mo_184476.sigma1 (n + 1) : ℂ) * q ^ (n + 1)‖) hsum_s1.norm ?_
      · intro n
        rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_natCast]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg q) _)
        unfold OMA.S_mo_184476.sigma1Prime OMA.S_mo_184476.sigma1
        exact_mod_cast Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hqN : ‖q ^ N‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq hN.ne_zero
    have hsum_s1N : Summable (fun n : ℕ ↦ (OMA.S_mo_184476.sigma1 (n + 1) : ℂ) * (q ^ N) ^ (n + 1)) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2) * ‖q ^ N‖ ^ (n + 1)) ?_ ?_
      · have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2) * ‖q ^ N‖ ^ n) :=
          summable_pow_mul_geometric_of_norm_lt_one 2 (by simpa [abs_of_nonneg (norm_nonneg _)] using hqN)
        exact hbase.comp_injective Nat.succ_injective
      · intro n
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (hsigma_le (n + 1)) (pow_nonneg (norm_nonneg _) _)
    have hsum_ind : Summable (fun n : ℕ ↦ if N ∣ n + 1 then (OMA.S_mo_184476.sigma1 ((n + 1) / N) : ℂ) * q ^ (n + 1) else 0) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖(OMA.S_mo_184476.sigma1 (n + 1) : ℂ) * q ^ (n + 1)‖) hsum_s1.norm ?_
      intro n
      split_ifs with hd
      · rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_natCast]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg q) _)
        have hle_div : (n + 1) / N ≤ n + 1 := Nat.div_le_self _ _
        have hle_s : OMA.S_mo_184476.sigma1 ((n + 1) / N) ≤ OMA.S_mo_184476.sigma1 (n + 1) := by
          unfold OMA.S_mo_184476.sigma1
          apply Finset.sum_le_sum_of_subset
          intro d hd_mem
          rw [Nat.mem_divisors] at hd_mem ⊢
          exact ⟨hd_mem.1.trans (Nat.div_dvd_of_dvd hd), Nat.succ_ne_zero n⟩
        exact_mod_cast hle_s
      · rw [norm_zero]; exact norm_nonneg _
    have hreindex : (∑' n : ℕ, if N ∣ n + 1 then (OMA.S_mo_184476.sigma1 ((n + 1) / N) : ℂ) * q ^ (n + 1) else 0) =
        ∑' k : ℕ, (OMA.S_mo_184476.sigma1 (k + 1) : ℂ) * (q ^ N) ^ (k + 1) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ N * (k.1 + 1) - 1) ?_ ?_ ?_
      · intro a b hab
        dsimp only at hab
        have ha1 : 1 ≤ N * (a.1 + 1) := Nat.mul_pos hN.pos (Nat.succ_pos a.1)
        have hb1 : 1 ≤ N * (b.1 + 1) := Nat.mul_pos hN.pos (Nat.succ_pos b.1)
        have hmul : N * (a.1 + 1) = N * (b.1 + 1) := by omega
        have hk : a.1 + 1 = b.1 + 1 := Nat.eq_of_mul_eq_mul_left hN.pos hmul
        exact Subtype.ext (by omega)
      · intro n hn
        simp only [Function.mem_support, ne_eq] at hn
        by_cases hdn : N ∣ n + 1
        · rcases hdn with ⟨m, hm⟩
          have hm_pos : 0 < m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            subst hm0; omega
          refine ⟨⟨m - 1, ?_⟩, ?_⟩
          · have heq_k : m - 1 + 1 = m := by omega
            have hq_eq : (q ^ N) ^ (m - 1 + 1) = q ^ (n + 1) := by rw [← pow_mul, heq_k, ← hm]
            have hdiv_eq : (n + 1) / N = m := by rw [hm, Nat.mul_div_cancel_left m hN.pos]
            have hdn' : N ∣ n + 1 := ⟨m, hm⟩
            simp only [if_pos hdn', hdiv_eq, ne_eq] at hn
            rw [heq_k] at hq_eq
            simp only [Function.mem_support, heq_k, hq_eq, ne_eq]
            exact hn
          · have heq_k : m - 1 + 1 = m := by omega
            dsimp only
            rw [heq_k, ← hm]; omega
        · rw [if_neg hdn] at hn; exact False.elim (hn rfl)
      · intro k
        have hpos : 1 ≤ N * (k.1 + 1) := Nat.mul_pos hN.pos (Nat.succ_pos k.1)
        have hsucc : N * (k.1 + 1) - 1 + 1 = N * (k.1 + 1) := by omega
        rw [hsucc, if_pos (dvd_mul_right N (k.1 + 1)), Nat.mul_div_cancel_left (k.1 + 1) hN.pos, ← pow_mul]
    have hsplit : (∑' n : ℕ, (OMA.S_mo_184476.sigma1Prime N (n + 1) : ℂ) * q ^ (n + 1)) +
        (N : ℂ) * (∑' k : ℕ, (OMA.S_mo_184476.sigma1 (k + 1) : ℂ) * (q ^ N) ^ (k + 1)) =
        ∑' n : ℕ, (OMA.S_mo_184476.sigma1 (n + 1) : ℂ) * q ^ (n + 1) := by
      rw [← hreindex, ← tsum_mul_left, ← Summable.tsum_add hsum_s1p (hsum_ind.mul_left (N : ℂ))]
      congr 1
      ext n
      by_cases hd : N ∣ n + 1
      · rw [if_pos hd]
        have hr := (hrec (n + 1) (Nat.succ_pos n)).1 hd
        have hrC : (OMA.S_mo_184476.sigma1Prime N (n + 1) : ℂ) + (N : ℂ) * (OMA.S_mo_184476.sigma1 ((n + 1) / N) : ℂ) =
            (OMA.S_mo_184476.sigma1 (n + 1) : ℂ) := by exact_mod_cast hr
        linear_combination q ^ (n + 1) * hrC
      · rw [if_neg hd, mul_zero, add_zero]
        have hr := (hrec (n + 1) (Nat.succ_pos n)).2 hd
        simp [hr]
    refine ⟨hsum_s1p, ?_⟩
    unfold OMA.S_mo_184476.eisenstein2Series
    linear_combination hsplit
