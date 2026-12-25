import OMAStatements.S_mo_333296

open OMA.S_mo_333296

private lemma vogan_pow_zero {K : Type} [Field K] {n : ℕ}
    (s x : Matrix (Fin n) (Fin n) K) (q : K)
    (hs : IsUnit s) (hq : q ≠ 0)
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ n → q ^ k ≠ 1)
    (hV : InVogan s q x) : x ^ n = 0 := by
  classical
  -- Pass to the algebraic closure L of K so charpoly splits completely
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let sL : Matrix (Fin n) (Fin n) L := s.map ι
  let xL : Matrix (Fin n) (Fin n) L := x.map ι
  have hVL : sL * xL = (ι q) • (xL * sL) := by
    ext i j
    have := congrArg (fun M : Matrix (Fin n) (Fin n) K => ι (M i j)) hV
    simpa [sL, xL, Matrix.mul_apply, map_sum, map_mul] using this
  have hqL : ι q ≠ 0 := (map_ne_zero ι).mpr hq
  have hpowL : ∀ k : ℕ, 1 ≤ k → k ≤ n → (ι q) ^ k ≠ 1 := fun k h1 h2 h => by
    apply hpow k h1 h2
    exact ι.injective (by simpa [map_pow] using h)
  have hsL_unit : IsUnit sL := by
    obtain ⟨u, rfl⟩ := hs
    exact ⟨⟨(u : Matrix (Fin n) (Fin n) K).map ι, ((u⁻¹ : _) : Matrix (Fin n) (Fin n) K).map ι,
      by rw [← Matrix.map_mul]; simp, by rw [← Matrix.map_mul]; simp⟩, rfl⟩
  -- Every nonzero eigenvalue μ of xL generates n+1 distinct eigenvalues μ / q^k
  have hroot_zero : ∀ μ : L, xL.charpoly.IsRoot μ → μ = 0 := by
    intro μ hμ
    by_contra hμ_ne
    -- μ is an eigenvalue, so there is v ≠ 0 with xL.mulVec v = μ • v
    have hdet0 : (Matrix.scalar (Fin n) μ - xL).det = 0 := by
      have := hμ
      rwa [Polynomial.IsRoot, Matrix.eval_charpoly] at this
    obtain ⟨v₀, hv₀_ne, hv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have heig₀ : xL.mulVec v₀ = μ • v₀ := by
      have := sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv₀)
      exact this.symm
    obtain ⟨uL, huL⟩ := hsL_unit
    have hstep : ∀ (v : Fin n → L) (lam : L), xL.mulVec v = lam • v →
        xL.mulVec (sL.mulVec v) = (ι q⁻¹ * lam) • (sL.mulVec v) := by
      intro v lam hv
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) L => M.mulVec v) hVL
      simp only [Matrix.mulVec_mulVec, Matrix.smul_mulVec] at h1
      have h1' : sL.mulVec (xL.mulVec v) = (ι q) • (xL.mulVec (sL.mulVec v)) := by
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hv, Matrix.mulVec_smul] at h1'
      have := congrArg (fun w : Fin n → L => (ι q⁻¹) • w) h1'
      simp only [smul_smul, ← map_mul, inv_mul_cancel₀ hq, map_one, one_smul] at this
      exact this.symm
    have hseq : ∀ k : ℕ, xL.mulVec ((sL ^ k).mulVec v₀) = ((ι q⁻¹) ^ k * μ) • ((sL ^ k).mulVec v₀) := by
      intro k; induction k with
      | zero => simp [heig₀]
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, hstep _ _ ih, pow_succ', mul_assoc]
    have hne_seq : ∀ k : ℕ, (sL ^ k).mulVec v₀ ≠ 0 := by
      intro k hk
      have hinv : ((uL⁻¹ : _) : Matrix (Fin n) (Fin n) L) ^ k * sL ^ k = 1 := by
        rw [← huL, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          inv_pow, inv_mul_cancel, Units.val_one]
      have := congrArg (fun w => (((uL⁻¹ : _) : Matrix (Fin n) (Fin n) L) ^ k).mulVec w) hk
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hv₀_ne this
    -- The n+1 vectors (sL^k).mulVec v₀ for k : Fin (n+1) have distinct eigenvalues, hence are LI!
    let ev : Fin (n + 1) → L := fun k => (ι q⁻¹) ^ k.1 * μ
    have hev_inj : Function.Injective ev := by
      intro i j hij
      dsimp only [ev] at hij
      have h1 : (ι q⁻¹) ^ i.1 = (ι q⁻¹) ^ j.1 := mul_right_cancel₀ hμ_ne hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h2 : (ι q) ^ (j.1 - i.1) = 1 := by
          have : (ι q⁻¹) ^ i.1 * (ι q) ^ (j.1 - i.1) = (ι q⁻¹) ^ j.1 * (ι q) ^ (j.1 - i.1) := by
            rw [h1]
          have hc : (ι q⁻¹) ^ j.1 * (ι q) ^ (j.1 - i.1) = (ι q⁻¹) ^ i.1 := by
            set d : ℕ := j.1 - i.1
            have hj : j.1 = i.1 + d := by omega
            rw [hj, pow_add, mul_assoc, ← mul_pow, ← map_mul, inv_mul_cancel₀ hq, map_one, one_pow, mul_one]
          rw [hc] at this
          exact mul_left_cancel₀ (pow_ne_zero i.1 ((map_ne_zero ι).mpr (inv_ne_zero hq))) (by simpa using this)
        exact hpowL (j.1 - i.1) (by omega) (by omega) h2
      · have h2 : (ι q) ^ (i.1 - j.1) = 1 := by
          have : (ι q⁻¹) ^ j.1 * (ι q) ^ (i.1 - j.1) = (ι q⁻¹) ^ i.1 * (ι q) ^ (i.1 - j.1) := by
            rw [h1]
          have hc : (ι q⁻¹) ^ i.1 * (ι q) ^ (i.1 - j.1) = (ι q⁻¹) ^ j.1 := by
            set d : ℕ := i.1 - j.1
            have hi : i.1 = j.1 + d := by omega
            rw [hi, pow_add, mul_assoc, ← mul_pow, ← map_mul, inv_mul_cancel₀ hq, map_one, one_pow, mul_one]
          rw [hc] at this
          exact mul_left_cancel₀ (pow_ne_zero j.1 ((map_ne_zero ι).mpr (inv_ne_zero hq))) (by simpa using this)
        exact hpowL (i.1 - j.1) (by omega) (by omega) h2
    let T : (Fin n → L) →ₗ[L] (Fin n → L) := xL.toLin'
    have hli : LinearIndependent L (fun k : Fin (n + 1) => (sL ^ k.1).mulVec v₀) :=
      (Module.End.eigenvectors_linearIndependent' T ev hev_inj
        (fun k => (sL ^ k.1).mulVec v₀)
        (fun k => ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [ev, T, Matrix.toLin'_apply] using hseq k.1), hne_seq k.1⟩))
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_pi] at hcard
    omega
  -- Since charpoly splits over L and all roots are 0, charpoly = X^n
  have hchar : xL.charpoly = Polynomial.X ^ n := by
    have hsplit : xL.charpoly.Splits := IsAlgClosed.splits _
    have hmon : xL.charpoly.Monic := Matrix.charpoly_monic xL
    have hdeg : xL.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hprod := hsplit.eq_prod_roots_of_monic hmon
    have hroots : xL.charpoly.roots = Multiset.replicate n (0 : L) := by
      have hcard : xL.charpoly.roots.card = n := hsplit.natDegree_eq_card_roots.symm.trans hdeg
      exact Multiset.eq_replicate.mpr ⟨hcard, fun μ hμ =>
        hroot_zero μ ((Polynomial.mem_roots hmon.ne_zero).mp hμ)⟩
    rw [hprod, hroots, Multiset.map_replicate, Multiset.prod_replicate, map_zero, sub_zero]
  -- Cayley-Hamilton gives xL^n = 0, and injectivity of ι gives x^n = 0
  have hch := Matrix.aeval_self_charpoly xL
  rw [hchar, map_pow, Polynomial.aeval_X] at hch
  have hpow_map : (x ^ n).map ι = xL ^ n := (ι.mapMatrix).map_pow x n
  ext i j
  have := congrArg (fun M : Matrix (Fin n) (Fin n) L => M i j) (hpow_map.trans hch)
  exact ι.injective (by simpa using this)

theorem OMA.solution : type_of% @OMA.S_mo_333296.main := by
  intro K _
  refine ⟨fun n s x q hs hq hpow hV => vogan_pow_zero s x q hs hq hpow hV, ?_, ?_⟩
  -- (2) Linear subspace + centralizer invariance
  · intro n s q
    refine ⟨by simp [InVogan], ?_, ?_, ?_⟩
    · intro x y hx hy
      dsimp only [InVogan] at hx hy ⊢
      rw [mul_add, add_mul, smul_add, hx, hy]
    · intro c x hx
      dsimp only [InVogan] at hx ⊢
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm, hx]
    · intro g x hg hx
      dsimp only [InVogan] at hx ⊢
      have hgi : Commute ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) s := by
        change ((g⁻¹ : _) : Matrix (Fin n) (Fin n) K) * s = s * ((g⁻¹ : _) : Matrix (Fin n) (Fin n) K)
        have := congrArg (fun M => ((g⁻¹ : _) : Matrix (Fin n) (Fin n) K) * M * ((g⁻¹ : _) : Matrix (Fin n) (Fin n) K)) hg.eq
        simpa [Matrix.mul_assoc] using this.symm
      calc s * ((g : Matrix (Fin n) (Fin n) K) * x * ((g⁻¹ : _) : Matrix (Fin n) (Fin n) K))
          = (s * (g : Matrix (Fin n) (Fin n) K)) * x * ((g⁻¹ : _) : Matrix (Fin n) (Fin n) K) := by simp [Matrix.mul_assoc]
        _ = (g : Matrix (Fin n) (Fin n) K) * (s * x) * ((g⁻¹ : _) : Matrix (Fin n) (Fin n) K) := by rw [← hg.eq]; simp [Matrix.mul_assoc]
        _ = q • ((g : Matrix (Fin n) (Fin n) K) * (x * s) * ((g⁻¹ : _) : Matrix (Fin n) (Fin n) K)) := by
            rw [hx, Matrix.mul_smul, Matrix.smul_mul]
        _ = q • ((g : Matrix (Fin n) (Fin n) K) * x * (s * ((g⁻¹ : _) : Matrix (Fin n) (Fin n) K))) := by
            simp [Matrix.mul_assoc]
        _ = q • ((g : Matrix (Fin n) (Fin n) K) * x * ((g⁻¹ : _) : Matrix (Fin n) (Fin n) K) * s) := by
            rw [hgi.eq.symm]; simp [Matrix.mul_assoc]
  -- (3) GL_2 with s = diag(q, 1)
  · intro q hq hq1 hq2
    let s : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![q, 1]
    have hiff : ∀ x : Matrix (Fin 2) (Fin 2) K, InVogan s q x ↔ (x 0 0 = 0 ∧ x 1 0 = 0 ∧ x 1 1 = 0) := by
      intro x
      constructor
      · intro h
        have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h
        have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) h
        have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) h
        simp only [s, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h00 h10 h11
        refine ⟨?_, ?_, ?_⟩
        · have : q * (q - 1) * x 0 0 = 0 := by linear_combination -h00
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hq (sub_ne_zero.mpr hq1))
        · have : (q ^ 2 - 1) * x 1 0 = 0 := by linear_combination -h10
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hq2)
        · have : (q - 1) * x 1 1 = 0 := by linear_combination -h11
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hq1)
      · rintro ⟨h00, h10, h11⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [s, Matrix.diagonal_mul, Matrix.mul_diagonal, h00, h10, h11]
    refine ⟨hiff, ?_⟩
    intro x y hx hy hx0 hy0
    obtain ⟨hx00, hx10, hx11⟩ := (hiff x).mp hx
    obtain ⟨hy00, hy10, hy11⟩ := (hiff y).mp hy
    have hx01 : x 0 1 ≠ 0 := by
      intro h0; apply hx0; ext i j; fin_cases i <;> fin_cases j <;> simp [hx00, hx10, hx11, h0]
    have hy01 : y 0 1 ≠ 0 := by
      intro h0; apply hy0; ext i j; fin_cases i <;> fin_cases j <;> simp [hy00, hy10, hy11, h0]
    let a : K := y 0 1 / x 0 1
    have ha : a ≠ 0 := div_ne_zero hy01 hx01
    let gM : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![a, 1]
    let gInv : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![a⁻¹, 1]
    let g : (Matrix (Fin 2) (Fin 2) K)ˣ :=
      ⟨gM, gInv, by ext i j; fin_cases i <;> fin_cases j <;> simp [gM, gInv, Matrix.diagonal_mul_diagonal, ha],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [gM, gInv, Matrix.diagonal_mul_diagonal, ha]⟩
    refine ⟨g, ?_, ?_⟩
    · change gM * s = s * gM
      ext i j; fin_cases i <;> fin_cases j <;> simp [gM, s, Matrix.diagonal_mul_diagonal, mul_comm]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [g, gM, gInv, Matrix.diagonal_mul, Matrix.mul_diagonal, hx00, hx10, hx11, hy00, hy10, hy11,
          a, div_mul_cancel₀ _ hx01]
