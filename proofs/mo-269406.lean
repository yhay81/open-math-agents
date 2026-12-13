import OMAStatements.S_mo_269406

-- Problem: Existence and properties of the stable norm via Fekete's lemma (MathOverflow 269406)
-- Upstream: statements/mo-269406.lean (declaration OMA.S_mo_269406.main)
-- Credit: @yhay81

open OMA.S_mo_269406 in
theorem OMA.solution : type_of% @OMA.S_mo_269406.main := by
  intro A _ l hnonneg hsub
  have hsub_seq : ∀ h : A, Subadditive (fun n : ℕ => l (n • h)) := fun h m n => by
    dsimp only
    rw [add_nsmul]
    exact hsub (m • h) (n • h)
  have hbdd : ∀ h : A, BddBelow (Set.range fun n : ℕ => l (n • h) / (n : ℝ)) := fun h =>
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hnonneg _) (Nat.cast_nonneg n)⟩
  let s : A → ℝ := fun h => (hsub_seq h).lim
  have htend : ∀ h : A, Filter.Tendsto (fun n : ℕ => l (n • h) / (n : ℝ)) Filter.atTop (nhds (s h)) :=
    fun h => (hsub_seq h).tendsto_lim (hbdd h)
  refine ⟨s, htend, ?_, ?_, ?_⟩
  · intro h
    constructor
    · exact ge_of_tendsto (htend h) (Filter.Eventually.of_forall fun n =>
        div_nonneg (hnonneg _) (Nat.cast_nonneg n))
    · have h1 := (hsub_seq h).lim_le_div (hbdd h) one_ne_zero
      simpa using h1
  · intro h₁ h₂
    have hsum := (htend h₁).add (htend h₂)
    refine le_of_tendsto_of_tendsto (htend (h₁ + h₂)) hsum (Filter.Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← add_div, smul_add]
    exact div_le_div_of_nonneg_right (hsub _ _) (Nat.cast_nonneg n)
  · intro k h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_smul, Nat.cast_zero, zero_mul]
      have h0 : Filter.Tendsto (fun n : ℕ => l 0 / (n : ℝ)) Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h0' : (fun n : ℕ => l (n • (0 : A)) / (n : ℝ)) = fun n : ℕ => l 0 / (n : ℝ) := by
        funext n; simp
      rw [← h0'] at h0
      exact tendsto_nhds_unique (htend 0) h0
    · have hmul_top : Filter.Tendsto (fun n : ℕ => n * k) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨b, fun n hn => ?_⟩
        exact le_trans hn (Nat.le_mul_of_pos_right n hk)
      have hcomp := ((htend h).comp hmul_top).const_mul (k : ℝ)
      have heq : (fun n : ℕ => l (n • (k • h)) / (n : ℝ)) =ᶠ[Filter.atTop]
          fun n : ℕ => (k : ℝ) * (l ((n * k) • h) / ((n * k : ℕ) : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        rw [smul_smul, Nat.cast_mul]
        field_simp [hk0, hn0]
      have hlim := hcomp.congr' heq.symm
      exact tendsto_nhds_unique (htend (k • h)) hlim
