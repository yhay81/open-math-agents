import OMAStatements.S_mo_395428
import Mathlib

open OMA.S_mo_395428

private noncomputable def cohVac (α : ℕ → ℂ) (n : ℕ →₀ ℕ) : ℂ :=
  ∏ j ∈ n.support, (α j ^ n j / (Real.sqrt (Nat.factorial (n j)) : ℂ))

private lemma cohVac_norm_sq (α : ℕ → ℂ) (n : ℕ →₀ ℕ) :
    ‖cohVac α n‖ ^ 2 = ∏ j ∈ n.support, (‖α j‖ ^ 2) ^ (n j) / (Nat.factorial (n j) : ℝ) := by
  unfold cohVac
  rw [norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm (n j) 2, pow_mul]

private lemma cohVac_annihilate (α : ℕ → ℂ) (j : ℕ) (n : ℕ →₀ ℕ) :
    annihilate j (cohVac α) n = α j * cohVac α n := by
  unfold annihilate cohVac
  let S : Finset ℕ := insert j n.support
  have hprod_eq : ∀ m : ℕ →₀ ℕ, m.support ⊆ S →
      ∏ i ∈ m.support, (α i ^ m i / (Real.sqrt (Nat.factorial (m i)) : ℂ)) =
        ∏ i ∈ S, (α i ^ m i / (Real.sqrt (Nat.factorial (m i)) : ℂ)) := fun m hm =>
    Finset.prod_subset hm fun i _ hi => by
      have hm0 : m i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [hm0]
  let m : ℕ →₀ ℕ := n + Finsupp.single j 1
  have h1 : m.support ⊆ S := by
    intro i hi
    have hmem := Finsupp.support_add hi
    rcases Finset.mem_union.mp hmem with hn | hs
    · exact Finset.mem_insert_of_mem hn
    · have hij : i = j := Finsupp.support_single_subset hs |> Finset.mem_singleton.mp
      subst hij; exact Finset.mem_insert_self _ _
  have h2 : n.support ⊆ S := Finset.subset_insert _ _
  change (Real.sqrt ((n j : ℝ) + 1) : ℂ) *
      ∏ i ∈ m.support, (α i ^ m i / (Real.sqrt (Nat.factorial (m i)) : ℂ)) =
    α j * ∏ i ∈ n.support, (α i ^ n i / (Real.sqrt (Nat.factorial (n i)) : ℂ))
  rw [hprod_eq m h1, hprod_eq n h2]
  rw [← Finset.mul_prod_erase S _ (Finset.mem_insert_self j n.support),
    ← Finset.mul_prod_erase S _ (Finset.mem_insert_self j n.support)]
  have hrest : ∏ i ∈ S.erase j, (α i ^ m i / (Real.sqrt (Nat.factorial (m i)) : ℂ)) =
      ∏ i ∈ S.erase j, (α i ^ n i / (Real.sqrt (Nat.factorial (n i)) : ℂ)) :=
    Finset.prod_congr rfl fun i hi => by
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hmi : m i = n i := by
        dsimp only [m]; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, add_zero]
      rw [hmi]
  rw [hrest]
  have hadd : m j = n j + 1 := by simp [m]
  rw [hadd]
  have hfac : Real.sqrt (Nat.factorial (n j + 1)) =
      Real.sqrt ((n j : ℝ) + 1) * Real.sqrt (Nat.factorial (n j)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.sqrt_mul (by positivity)]
  have hne : (Real.sqrt ((n j : ℝ) + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hfac, Complex.ofReal_mul, pow_succ]
  field_simp [hne]

theorem OMA.solution : type_of% @OMA.S_mo_395428.main := by
  intro α
  constructor
  · rintro ⟨ψ, hsumm, hne, heig⟩
    have hformula : ∀ (k : ℕ) (n : ℕ →₀ ℕ), n.sum (fun _ e => e) = k →
        ψ n = ψ 0 * cohVac α n := by
      intro k
      induction k with
      | zero =>
        intro n hn
        have hn0 : n = 0 := by
          ext i
          by_contra hi
          have hmem : i ∈ n.support := Finsupp.mem_support_iff.mpr hi
          have hge : n i ≤ n.sum (fun _ e => e) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          have h0i : n i = 0 := by omega
          exact hi h0i
        subst hn0
        simp [cohVac]
      | succ k ih =>
        intro n hn
        have hsupp_ne : n.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have : n.sum (fun _ e => e) = 0 := by simp [Finsupp.sum, hemp]
          omega
        obtain ⟨j, hj⟩ := hsupp_ne
        have hnj_pos : 0 < n j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        let m : ℕ →₀ ℕ := n - Finsupp.single j 1
        have hm_add : m + Finsupp.single j 1 = n := by
          ext i
          simp only [m, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hij : j = i
          · subst hij; simp; omega
          · simp [hij]
        have hm_sum : m.sum (fun _ e => e) = k := by
          have htot : (m + Finsupp.single j 1).sum (fun _ e => e) =
              m.sum (fun _ e => e) + 1 := by
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl]
          rw [hm_add, hn] at htot; omega
        have hrec := heig j m
        unfold annihilate at hrec
        rw [hm_add] at hrec
        have hih := ih m hm_sum
        rw [hih] at hrec
        have hsqrt_ne : (Real.sqrt ((m j : ℝ) + 1) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
        have hcohv := cohVac_annihilate α j m
        unfold annihilate at hcohv
        rw [hm_add] at hcohv
        have hmul : (Real.sqrt ((m j : ℝ) + 1) : ℂ) * ψ n =
            (Real.sqrt ((m j : ℝ) + 1) : ℂ) * (ψ 0 * cohVac α n) := by
          calc (Real.sqrt ((m j : ℝ) + 1) : ℂ) * ψ n
              = α j * (ψ 0 * cohVac α m) := hrec
            _ = ψ 0 * (α j * cohVac α m) := by ring
            _ = ψ 0 * ((Real.sqrt ((m j : ℝ) + 1) : ℂ) * cohVac α n) := by rw [← hcohv]
            _ = (Real.sqrt ((m j : ℝ) + 1) : ℂ) * (ψ 0 * cohVac α n) := by ring
        exact mul_left_cancel₀ hsqrt_ne hmul
    have hψ0_ne : ψ 0 ≠ 0 := by
      intro h0
      apply hne
      funext n
      rw [hformula (n.sum fun _ e => e) n rfl, h0, zero_mul]
      rfl
    have hpos : 0 < ‖ψ 0‖ ^ 2 := by positivity
    have hcomp : Summable (fun j : ℕ => ‖ψ (Finsupp.single j 1)‖ ^ 2) :=
      hsumm.comp_injective fun i j h => by
        have h1 := congr_arg (fun m : ℕ →₀ ℕ => m i) h
        by_contra hij
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at h1
        exact one_ne_zero h1
    refine (hcomp.mul_left (‖ψ 0‖ ^ 2)⁻¹).congr fun j => ?_
    have hsupp1 : (Finsupp.single j 1).support = {j} := by
      ext i; simp [Finsupp.mem_support_iff, Finsupp.single_apply, eq_comm]
    rw [hformula 1 (Finsupp.single j 1) (Finsupp.sum_single_index rfl), norm_mul, mul_pow,
      cohVac_norm_sq, hsupp1, Finset.prod_singleton]
    simp only [Finsupp.single_eq_same, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    field_simp [hpos.ne']
  · intro hα
    refine ⟨cohVac α, ?_, ?_, fun j n => cohVac_annihilate α j n⟩
    · refine summable_of_sum_le (c := Real.exp (∑' j : ℕ, ‖α j‖ ^ 2))
        (fun n => sq_nonneg _) fun T => ?_
      have hconv : ∑ n ∈ T, ‖cohVac α n‖ ^ 2 =
          ∑ n ∈ T, (∏ j ∈ n.support, (‖α j‖ ^ 2) ^ n j / (Nat.factorial (n j) : ℝ)) :=
        Finset.sum_congr rfl fun n _ => cohVac_norm_sq α n
      rw [hconv]
      let M : Finset ℕ := T.biUnion Finsupp.support
      have hsub : ∀ n ∈ T, n.support ⊆ M := fun n hn => Finset.subset_biUnion_of_mem _ hn
      let B : ℕ := T.sup fun n => n.support.sup n
      let box : Finset (M → ℕ) := Fintype.piFinset fun _ : M => Finset.range (B + 1)
      let emb : (ℕ →₀ ℕ) → (M → ℕ) := fun n j => n j.1
      have hinj : Set.InjOn emb T := by
        intro n₁ hn₁ n₂ hn₂ heq
        ext i
        by_cases hi : i ∈ M
        · exact congr_fun heq ⟨i, hi⟩
        · have h1 : n₁ i = 0 := Finsupp.notMem_support_iff.mp fun h => hi (hsub n₁ hn₁ h)
          have h2 : n₂ i = 0 := Finsupp.notMem_support_iff.mp fun h => hi (hsub n₂ hn₂ h)
          rw [h1, h2]
      have hmap : T.image emb ⊆ box := by
        intro f hf
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hf
        rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_range]
        have h1 : n j.1 ≤ n.support.sup n := by
          by_cases hj : j.1 ∈ n.support
          · exact Finset.le_sup (f := n) hj
          · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
        have h2 : n.support.sup n ≤ B := Finset.le_sup (f := fun m : ℕ →₀ ℕ => m.support.sup m) hn
        exact Nat.lt_succ_of_le (h1.trans h2)
      have hterm_eq : ∀ n ∈ T,
          (∏ j ∈ n.support, (‖α j‖ ^ 2) ^ n j / (Nat.factorial (n j) : ℝ)) =
            ∏ j : M, (‖α j.1‖ ^ 2) ^ (emb n j) / (Nat.factorial (emb n j) : ℝ) := by
        intro n hn
        rw [Finset.prod_subset (hsub n hn) fun i _ hi => by
          simp [Finsupp.notMem_support_iff.mp hi]]
        exact (Finset.prod_coe_sort M (fun i => (‖α i‖ ^ 2) ^ n i / (Nat.factorial (n i) : ℝ))).symm
      let gM : (M → ℕ) → ℝ := fun f =>
        ∏ j : M, (‖α j.1‖ ^ 2) ^ (f j) / (Nat.factorial (f j) : ℝ)
      have hstep1 : ∑ n ∈ T, (∏ j ∈ n.support, (‖α j‖ ^ 2) ^ n j / (Nat.factorial (n j) : ℝ)) =
          ∑ n ∈ T, gM (emb n) := Finset.sum_congr rfl hterm_eq
      have hstep2 : ∑ n ∈ T, gM (emb n) = ∑ f ∈ T.image emb, gM f :=
        (Finset.sum_image (f := gM) hinj).symm
      have hstep3 : ∑ f ∈ T.image emb, gM f ≤ ∑ f ∈ box, gM f :=
        Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => by positivity
      have hstep4 : ∑ f ∈ box, gM f =
          ∏ j : M, ∑ k ∈ Finset.range (B + 1), (‖α j.1‖ ^ 2) ^ k / (Nat.factorial k : ℝ) := by
        have hrhs : ∏ j : M, ∑ k ∈ Finset.range (B + 1), (‖α j.1‖ ^ 2) ^ k / (Nat.factorial k : ℝ) =
            ∏ j : M, ∑ k : Fin (B + 1), (‖α j.1‖ ^ 2) ^ (k : ℕ) / (Nat.factorial (k : ℕ) : ℝ) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Fin.sum_univ_eq_sum_range (fun k => (‖α j.1‖ ^ 2) ^ k / (Nat.factorial k : ℝ))]
        rw [hrhs, Fintype.prod_sum]
        refine Finset.sum_bij (fun f hf j => ⟨f j, Finset.mem_range.mp ((Fintype.mem_piFinset.mp hf) j)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun f₁ _ f₂ _ heq => funext fun j => congr_arg Fin.val (congr_fun heq j))
          (fun g _ => ⟨fun j => (g j).1, Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (g j).2,
            funext fun j => Fin.ext rfl⟩)
          (fun _ _ => rfl)
      have hstep5 : ∏ j : M, ∑ k ∈ Finset.range (B + 1), (‖α j.1‖ ^ 2) ^ k / (Nat.factorial k : ℝ) ≤
          ∏ j : M, Real.exp (‖α j.1‖ ^ 2) :=
        Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun _ _ => by positivity)
          fun j _ => Real.sum_le_exp_of_nonneg (sq_nonneg _) (B + 1)
      have hstep6 : ∏ j : M, Real.exp (‖α j.1‖ ^ 2) = Real.exp (∑ j ∈ M, ‖α j‖ ^ 2) := by
        rw [Finset.prod_coe_sort M (fun i => Real.exp (‖α i‖ ^ 2)), ← Real.exp_sum]
      have hstep7 : Real.exp (∑ j ∈ M, ‖α j‖ ^ 2) ≤ Real.exp (∑' j : ℕ, ‖α j‖ ^ 2) :=
        Real.exp_le_exp.mpr (hα.sum_le_tsum M fun _ _ => sq_nonneg _)
      exact ((hstep1.trans hstep2).le.trans hstep3).trans (hstep4.le.trans (hstep5.trans (hstep6.le.trans hstep7)))
    · intro h0
      have h1 := congr_fun h0 0
      simp [cohVac] at h1
