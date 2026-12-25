import OMAStatements.S_mo_107846

open OMA.S_mo_107846 Matrix
open scoped ComplexOrder

private lemma classOp_hist_eq (n m : ℕ) (P : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    classOp (hist P) = (List.ofFn P).reverse.prod := by
  induction n with
  | zero =>
    ext a b
    simp only [classOp, hist, List.ofFn_zero, List.reverse_nil, List.prod_nil, Matrix.one_apply,
      Finset.univ_eq_empty, Finset.prod_empty]
    let e : (Fin 1 → Fin m) ≃ Fin m :=
      { toFun := fun x => x 0, invFun := fun c _ => c,
        left_inv := fun x => by ext k; fin_cases k; rfl, right_inv := fun _ => rfl }
    rw [show Fin.last 0 = (0 : Fin 1) from rfl]
    rw [Fintype.sum_equiv e (fun x => if x 0 = b ∧ x 0 = a then (1 : ℂ) else 0)
      (fun c => if c = b ∧ c = a then (1 : ℂ) else 0) (fun _ => rfl)]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, show ∀ c : Fin m, ¬ (c = b ∧ c = a) from fun c ⟨h1, h2⟩ => hab (h2.symm.trans h1)]
  | succ n ih =>
    ext a b
    have hrev : (List.ofFn P).reverse.prod = P (Fin.last n) * (List.ofFn (P ∘ Fin.castSucc)).reverse.prod := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons]; rfl
    rw [hrev, Matrix.mul_apply, ← ih (P ∘ Fin.castSucc)]
    dsimp only [classOp, hist]
    let e : ((Fin (n + 1) → Fin m) × Fin m) ≃ (Fin (n + 2) → Fin m) :=
      { toFun := fun yc => Fin.snoc yc.1 yc.2
        invFun := fun x => (x ∘ Fin.castSucc, x (Fin.last (n + 1)))
        left_inv := fun ⟨y, c⟩ => by ext k <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
        right_inv := fun x => Fin.snoc_init_self x }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ y : Fin (n + 1) → Fin m,
        (∑ c : Fin m, if e (y, c) 0 = b ∧ e (y, c) (Fin.last (n + 1)) = a then
          ∏ k : Fin (n + 1), P k (e (y, c) k.succ) (e (y, c) k.castSucc) else 0) =
        P (Fin.last n) a (y (Fin.last n)) *
          if y 0 = b then ∏ k : Fin n, P k.castSucc (y k.succ) (y k.castSucc) else 0 := fun y => by
      have he0 : ∀ c, e (y, c) 0 = y 0 := fun c =>
        Fin.snoc_castSucc (α := fun _ => Fin m) c y (0 : Fin (n + 1))
      have heL : ∀ c, e (y, c) (Fin.last (n + 1)) = c := fun c =>
        Fin.snoc_last (α := fun _ => Fin m) c y
      simp_rw [he0, heL]
      rw [Finset.sum_eq_single a (fun c _ hc => if_neg fun h => hc h.2) (by simp)]
      by_cases hy0 : y 0 = b
      · rw [if_pos ⟨hy0, rfl⟩, if_pos hy0, Fin.prod_univ_castSucc]
        have hlast1 : e (y, a) (Fin.last n).succ = a := by
          have : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          rw [this]; exact heL a
        have hlast2 : e (y, a) (Fin.last n).castSucc = y (Fin.last n) :=
          Fin.snoc_castSucc (α := fun _ => Fin m) a y (Fin.last n)
        have hbody : ∀ k : Fin n, e (y, a) k.castSucc.succ = y k.succ ∧ e (y, a) k.castSucc.castSucc = y k.castSucc :=
          fun k => ⟨by
            have : k.castSucc.succ = k.succ.castSucc := by ext; simp
            rw [this]; exact Fin.snoc_castSucc (α := fun _ => Fin m) a y k.succ,
            Fin.snoc_castSucc (α := fun _ => Fin m) a y k.castSucc⟩
        rw [hlast1, hlast2, mul_comm]
        congr 1; refine Finset.prod_congr rfl fun k _ => by rw [(hbody k).1, (hbody k).2]
      · rw [if_neg fun h => hy0 h.1, if_neg hy0, mul_zero]
    simp_rw [hterm]
    calc ∑ y : Fin (n + 1) → Fin m,
            P (Fin.last n) a (y (Fin.last n)) *
              (if y 0 = b then ∏ k : Fin n, P k.castSucc (y k.succ) (y k.castSucc) else 0)
        = ∑ k : Fin m, ∑ y : Fin (n + 1) → Fin m,
            if y (Fin.last n) = k then
              P (Fin.last n) a k *
                (if y 0 = b then ∏ k' : Fin n, P k'.castSucc (y k'.succ) (y k'.castSucc) else 0)
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by simp
      _ = ∑ k : Fin m, P (Fin.last n) a k *
            ∑ y : Fin (n + 1) → Fin m,
              if y 0 = b ∧ y (Fin.last n) = k then
                ∏ k' : Fin n, P k'.castSucc (y k'.succ) (y k'.castSucc)
              else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp_all

private lemma classOp_add {n m : ℕ} (X Y : HistOp n m) :
    classOp (X + Y) = classOp X + classOp Y := by
  ext a b
  simp only [classOp, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

private lemma classOp_one {n m : ℕ} : classOp (1 : HistOp n m) = 1 := by
  have : (1 : HistOp n m) = hist (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    ext i j
    simp only [hist, Matrix.one_apply, funext_iff]
    by_cases h : ∀ k, i k = j k
    · simp [h]
    · rw [if_neg h]; push Not at h; obtain ⟨k, hk⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)).symm
  rw [this, classOp_hist_eq]
  simp

private lemma dec_add_left {n m : ℕ} (ρ F : Matrix (Fin m) (Fin m) ℂ) (X Y Z : HistOp n m) :
    dec ρ F (X + Y) Z = dec ρ F X Z + dec ρ F Y Z := by
  simp [dec, classOp_add, mul_add, add_mul, Matrix.trace_add]

private lemma dec_add_right {n m : ℕ} (ρ F : Matrix (Fin m) (Fin m) ℂ) (X Y Z : HistOp n m) :
    dec ρ F X (Y + Z) = dec ρ F X Y + dec ρ F X Z := by
  simp [dec, classOp_add, conjTranspose_add, mul_add, Matrix.trace_add]

private lemma trace_mul_conjTranspose_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    (M * Mᴴ).trace = ∑ i : Fin m, ∑ j : Fin m, ((Complex.normSq (M i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change M i j * starRingEnd ℂ (M i j) = _
  rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]

private lemma exists_factor_of_posSemidef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) : ∃ R : Matrix (Fin m) (Fin m) ℂ, A = Rᴴ * R := by
  let U : Matrix (Fin m) (Fin m) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  let D : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.diagonal fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)
  refine ⟨D * Uᴴ, ?_⟩
  have hDD : Dᴴ * D = Matrix.diagonal fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  have hspec : A = U * (Matrix.diagonal fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc,
      Function.comp_def] using hA.isHermitian.spectral_theorem
  rw [conjTranspose_mul, conjTranspose_conjTranspose, hspec]
  calc U * (Matrix.diagonal fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ
      = U * (Dᴴ * D) * Uᴴ := by rw [hDD]
    _ = U * Dᴴ * (D * Uᴴ) := by simp only [Matrix.mul_assoc]

private lemma dec_self_eq {n m : ℕ} {ρ F : Matrix (Fin m) (Fin m) ℂ}
    (hρ : ρ.PosSemidef) (hF : F.PosSemidef) (X : HistOp n m) :
    ∃ r : ℝ, 0 ≤ r ∧ dec ρ F X X = (r : ℂ) := by
  obtain ⟨R, hR⟩ := exists_factor_of_posSemidef hρ
  obtain ⟨S, hS⟩ := exists_factor_of_posSemidef hF
  let M : Matrix (Fin m) (Fin m) ℂ := S * classOp X * Rᴴ
  have htr : dec ρ F X X = (M * Mᴴ).trace := by
    dsimp only [dec, M]
    rw [hR, hS, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc (Sᴴ * S * classOp X * (Rᴴ * R) * (classOp X)ᴴ).trace
        = (Sᴴ * (S * classOp X * Rᴴ * (R * (classOp X)ᴴ))).trace := by simp only [Matrix.mul_assoc]
      _ = (S * classOp X * Rᴴ * (R * (classOp X)ᴴ) * Sᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (S * classOp X * Rᴴ * (R * ((classOp X)ᴴ * Sᴴ))).trace := by simp only [Matrix.mul_assoc]
  rw [htr, trace_mul_conjTranspose_eq]
  refine ⟨∑ i, ∑ j, Complex.normSq (M i j),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _, ?_⟩
  push_cast; rfl

private lemma dec_conj_symm {n m : ℕ} {ρ F : Matrix (Fin m) (Fin m) ℂ}
    (hρ : ρ.PosSemidef) (hF : F.PosSemidef) (X Y : HistOp n m) :
    dec ρ F Y X = star (dec ρ F X Y) := by
  dsimp only [dec]
  rw [← Matrix.trace_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hρ.isHermitian.eq, hF.isHermitian.eq,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  congr 1
  simp only [Matrix.mul_assoc]

private lemma forces_mono {n m : ℕ} {ρ F : Matrix (Fin m) (Fin m) ℂ}
    {W W' : World n m ρ F} {φ : Form (HistOp n m)} (h : W ≤ W') (hf : Forces W φ) :
    Forces W' φ := by
  induction φ generalizing W W' with
  | atom P => exact ⟨h hf.1, hf.2⟩
  | bot => exact hf
  | and φ ψ ih1 ih2 => exact ⟨ih1 h hf.1, ih2 h hf.2⟩
  | or φ ψ ih1 ih2 => exact hf.elim (fun h1 => Or.inl (ih1 h h1)) (fun h2 => Or.inr (ih2 h h2))
  | imp φ ψ _ _ => intro W'' hW'' hφ; exact hf W'' (le_trans h hW'') hφ

private lemma forces_congr_carrier {n m : ℕ} {ρ F : Matrix (Fin m) (Fin m) ℂ}
    {W W' : World n m ρ F} (heq : W.carrier = W'.carrier) (φ : Form (HistOp n m)) :
    Forces W φ ↔ Forces W' φ := by
  induction φ with
  | atom P => simp [Forces, heq]
  | bot => simp [Forces]
  | and φ ψ ih1 ih2 => simp [Forces, ih1, ih2]
  | or φ ψ ih1 ih2 => simp [Forces, ih1, ih2]
  | imp φ ψ _ _ =>
    simp only [Forces]
    refine forall_congr' fun W'' => ?_
    change (W.carrier ⊆ W''.carrier → _) ↔ (W'.carrier ⊆ W''.carrier → _)
    rw [heq]

private lemma nd_sound {n m : ℕ} {ρ F : Matrix (Fin m) (Fin m) ℂ}
    {Γ : List (Form (HistOp n m))} {φ : Form (HistOp n m)} (hd : Nd Γ φ) :
    ∀ W : World n m ρ F, (∀ ψ ∈ Γ, Forces W ψ) → Forces W φ := by
  induction hd with
  | ax hmem => exact fun _ hΓ => hΓ _ hmem
  | botE _ ih => exact fun W hΓ => (ih W hΓ).elim
  | andI _ _ ih1 ih2 => exact fun W hΓ => ⟨ih1 W hΓ, ih2 W hΓ⟩
  | andL _ ih => exact fun W hΓ => (ih W hΓ).1
  | andR _ ih => exact fun W hΓ => (ih W hΓ).2
  | orL _ ih => exact fun W hΓ => Or.inl (ih W hΓ)
  | orR _ ih => exact fun W hΓ => Or.inr (ih W hΓ)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro W hΓ
    rcases ih1 W hΓ with hφ | hψ
    · exact ih2 W fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | hχ; exact hφ; exact hΓ χ hχ
    · exact ih3 W fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | hχ; exact hψ; exact hΓ χ hχ
  | impI _ ih =>
    intro W hΓ W' hWW' hφ
    exact ih W' fun χ hχ => by
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact hφ
      · exact forces_mono hWW' (hΓ χ hχ)
  | impE _ _ ih1 ih2 => exact fun W hΓ => ih1 W hΓ W le_rfl (ih2 W hΓ)

private lemma exists_max_ge {n m : ℕ} {ρ F : Matrix (Fin m) (Fin m) ℂ} (W : World n m ρ F) :
    ∃ M : World n m ρ F, W ≤ M ∧ IsMax M := by
  let S : Set (World n m ρ F) := {U | W ≤ U}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ U0 ∈ c, ∃ ub ∈ S, ∀ U ∈ c, U ≤ ub := by
    intro c hc hch U0 hU0
    have hpair : ∀ P Q, P ∈ (⋃ U ∈ c, U.carrier) → Q ∈ (⋃ U ∈ c, U.carrier) →
        ∃ U ∈ c, P ∈ U.carrier ∧ Q ∈ U.carrier := by
      intro P Q hP hQ
      obtain ⟨U1, hU1, hPU1⟩ := Set.mem_iUnion₂.mp hP
      obtain ⟨U2, hU2, hQU2⟩ := Set.mem_iUnion₂.mp hQ
      rcases hch.total hU1 hU2 with h12 | h21
      · exact ⟨U2, hU2, h12 hPU1, hQU2⟩
      · exact ⟨U1, hU1, hPU1, h21 hQU2⟩
    let ub : World n m ρ F :=
      { carrier := ⋃ U ∈ c, U.carrier
        proj := fun P hP => by obtain ⟨U, _, hPU⟩ := Set.mem_iUnion₂.mp hP; exact U.proj P hPU
        comm := fun P hP Q hQ => by obtain ⟨U, _, hPU, hQU⟩ := hpair P Q hP hQ; exact U.comm P hPU Q hQU
        one_mem := Set.mem_iUnion₂.mpr ⟨U0, hU0, U0.one_mem⟩
        compl_mem := fun P hP => by
          obtain ⟨U, hUc, hPU⟩ := Set.mem_iUnion₂.mp hP
          exact Set.mem_iUnion₂.mpr ⟨U, hUc, U.compl_mem P hPU⟩
        mul_mem := fun P hP Q hQ => by
          obtain ⟨U, hUc, hPU, hQU⟩ := hpair P Q hP hQ
          exact Set.mem_iUnion₂.mpr ⟨U, hUc, U.mul_mem P hPU Q hQU⟩
        consistent := fun P hP Q hQ hPQ => by
          obtain ⟨U, _, hPU, hQU⟩ := hpair P Q hP hQ; exact U.consistent P hPU Q hQU hPQ }
    refine ⟨ub, fun P hP => Set.mem_iUnion₂.mpr ⟨U0, hU0, hc hU0 hP⟩,
      fun U hUc P hPU => Set.mem_iUnion₂.mpr ⟨U, hUc, hPU⟩⟩
  obtain ⟨M, hWM, hmax⟩ := zorn_le_nonempty₀ S hchain W (show W.carrier ⊆ W.carrier from Set.Subset.rfl)
  refine ⟨M, hWM, fun U hMU => hmax.2 (le_trans hWM hMU) hMU⟩

private def mkAtomWorld {ρ F : Matrix (Fin 3) (Fin 3) ℂ}
    (X : HistOp 1 3) (hXp : Xᴴ = X ∧ X * X = X) (hX0 : X ≠ 0) (hX1 : X ≠ 1)
    (h0l : ∀ Y : HistOp 1 3, dec ρ F 0 Y = 0)
    (h0r : ∀ Y : HistOp 1 3, dec ρ F Y 0 = 0)
    (hXc : dec ρ F X (1 - X) = 0) (hcX : dec ρ F (1 - X) X = 0) : World 1 3 ρ F where
  carrier := {0, 1, X, 1 - X}
  proj := by
    intro P hP
    rcases hP with h | h | h | h <;> rw [h]
    · simp
    · simp
    · exact hXp
    · refine ⟨by rw [conjTranspose_sub, conjTranspose_one, hXp.1], ?_⟩
      simp only [mul_sub, sub_mul, one_mul, mul_one, hXp.2]; abel
  comm := by
    intro P hP Q hQ
    rcases hP with hP | hP | hP | hP <;> rcases hQ with hQ | hQ | hQ | hQ <;>
      rw [hP, hQ] <;> simp [mul_sub, sub_mul]
  one_mem := by simp
  compl_mem := by
    intro P hP
    rcases hP with h | h | h | h <;> rw [h]
    · simp
    · simp
    · simp
    · rw [sub_sub_cancel]; simp
  mul_mem := by
    intro P hP Q hQ
    have h1 : X * (1 - X) = 0 := by rw [mul_sub, mul_one, hXp.2, sub_self]
    have h2 : (1 - X) * X = 0 := by rw [sub_mul, one_mul, hXp.2, sub_self]
    have h3 : (1 - X) * (1 - X) = 1 - X := by
      simp only [mul_sub, sub_mul, one_mul, mul_one, hXp.2]; abel
    rcases hP with hP | hP | hP | hP <;> rcases hQ with hQ | hQ | hQ | hQ <;>
      rw [hP, hQ] <;> simp [hXp.2, h1, h2, h3]
  consistent := by
    have hcX_ne0 : 1 - X ≠ 0 := fun h => hX1 (eq_of_sub_eq_zero h).symm
    have h3 : (1 - X) * (1 - X) = 1 - X := by
      simp only [mul_sub, sub_mul, one_mul, mul_one, hXp.2]; abel
    intro P hP Q hQ h
    rcases hP with hP | hP | hP | hP <;> rcases hQ with hQ | hQ | hQ | hQ <;> rw [hP, hQ] at h ⊢
    · exact h0l 0
    · exact h0l 1
    · exact h0l X
    · exact h0l (1 - X)
    · exact h0r 1
    · exfalso; exact one_ne_zero (α := HistOp 1 3) (by simpa using h)
    · exfalso; exact hX0 (by simpa using h)
    · exfalso; exact hcX_ne0 (by simpa using h)
    · exact h0r X
    · exfalso; exact hX0 (by simpa using h)
    · exfalso; exact hX0 (by rwa [hXp.2] at h)
    · exact hXc
    · exact h0r (1 - X)
    · exfalso; exact hcX_ne0 (by simpa using h)
    · exact hcX
    · exfalso; exact hcX_ne0 (by rwa [h3] at h)

private lemma rankOne_posSemidef (v : Fin 3 → ℂ) :
    (Matrix.of fun i j : Fin 3 => v i * star (v j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    apply Matrix.ext; intro i j
    simp [Matrix.conjTranspose_apply, mul_comm], fun x => ?_⟩
  have hcalc : star x ⬝ᵥ (Matrix.of fun i j : Fin 3 => v i * star (v j)) *ᵥ x =
      ((Complex.normSq (∑ j : Fin 3, star (v j) * x j) : ℝ) : ℂ) := by
    rw [show ((Complex.normSq (∑ j : Fin 3, star (v j) * x j) : ℝ) : ℂ) =
        star (∑ j : Fin 3, star (v j) * x j) * (∑ j : Fin 3, star (v j) * x j) by
      change _ = starRingEnd ℂ _ * _
      rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three,
      Pi.star_apply, star_add, star_mul', star_star]
    ring
  rw [hcalc]
  exact_mod_cast Complex.normSq_nonneg _

theorem OMA.solution : type_of% @OMA.S_mo_107846.main := by
  refine ⟨classOp_hist_eq, ?_, ?_⟩
  · intro n m ρ F hρ hF htr_ne
    obtain ⟨d1, hd1_nn, hd1_eq⟩ := dec_self_eq hρ hF (1 : HistOp n m)
    have hd1_val : dec ρ F (1 : HistOp n m) 1 = (F * ρ).trace := by simp [dec, classOp_one]
    have hd1_pos : 0 < d1 := by
      refine lt_of_le_of_ne hd1_nn ?_
      intro h0; apply htr_ne; rw [← hd1_val, hd1_eq, ← h0]; simp
    have hprob_eq : ∀ X : HistOp n m, prob ρ F X = (dec ρ F X X).re / d1 := fun X => by
      dsimp only [prob]; rw [hd1_eq, Complex.div_ofReal_re]
    have hmax_classical : ∀ W : World n m ρ F, IsMax W → ∀ φ : Form (HistOp n m), Forces W (φ.or φ.neg) := by
      intro W hmax φ
      by_cases hφ : Forces W φ
      · exact Or.inl hφ
      · refine Or.inr fun W' hWW' hφ' => ?_
        have hcar : W.carrier = W'.carrier := Set.Subset.antisymm hWW' (hmax hWW')
        exact hφ ((forces_congr_carrier hcar φ).mpr hφ')
    refine ⟨?_, ?_, ?_, hmax_classical, ?_⟩
    · intro W
      refine ⟨by rw [hprob_eq, hd1_eq, Complex.ofReal_re, div_self hd1_pos.ne'], ?_, ?_⟩
      · intro P _
        obtain ⟨r, hr_nn, hr_eq⟩ := dec_self_eq hρ hF P
        rw [hprob_eq, hr_eq, Complex.ofReal_re]; exact div_nonneg hr_nn hd1_pos.le
      · intro P hP Q hQ hPQ
        have hQP : Q * P = 0 := by rw [W.comm Q hQ P hP, hPQ]
        have hmem : P + Q ∈ W.carrier := by
          have heq : P + Q = 1 - (1 - P) * (1 - Q) := by
            simp only [mul_sub, sub_mul, one_mul, mul_one, hPQ]; abel
          rw [heq]; exact W.compl_mem _ (W.mul_mem _ (W.compl_mem P hP) _ (W.compl_mem Q hQ))
        refine ⟨hmem, ?_⟩
        have hPQ0 : dec ρ F P Q = 0 := W.consistent P hP Q hQ hPQ
        have hQP0 : dec ρ F Q P = 0 := by rw [dec_conj_symm hρ hF P Q, hPQ0, star_zero]
        rw [hprob_eq, dec_add_left, dec_add_right, dec_add_right, hPQ0, hQP0, add_zero, zero_add,
          Complex.add_re, add_div, ← hprob_eq, ← hprob_eq]
    · intro W W' φ h hf; exact forces_mono h hf
    · intro Γ φ hd W hΓ; exact nd_sound hd W hΓ
    · intro W φ
      constructor
      · intro hnn M hWM hmax
        rcases hmax_classical M hmax φ with hφ | hnφ
        · exact hφ
        · exact (hnn M hWM hnφ).elim
      · intro hall W' hWW' hnφ
        obtain ⟨M, hW'M, hmax⟩ := exists_max_ge W'
        exact hnφ M hW'M (hall M (le_trans hWW' hW'M) hmax)
  -- Three-box paradox counterexample in dim 3, n = 1
  · let e0 : Fin 3 → ℂ := ![1, 1, 1]
    let f0 : Fin 3 → ℂ := ![1, 1, -1]
    let ρ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => e0 i * star (e0 j)
    let F : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => f0 i * star (f0 j)
    let A0 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 0, 0]
    let B0 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 1, 0]
    let lift1 : Matrix (Fin 3) (Fin 3) ℂ → HistOp 1 3 := fun M i j => M (i 0) (j 0)
    let A : HistOp 1 3 := lift1 A0
    let B : HistOp 1 3 := lift1 B0
    have hρ_psd : ρ.PosSemidef := rankOne_posSemidef e0
    have hF_psd : F.PosSemidef := rankOne_posSemidef f0
    have hclass1 : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, classOp (lift1 M) = M := fun M => by
      have : lift1 M = hist ![M] := by ext i j; simp [lift1, hist]
      rw [this, classOp_hist_eq]; simp
    have hdec1 : ∀ M N : Matrix (Fin 3) (Fin 3) ℂ,
        dec ρ F (lift1 M) (lift1 N) =
          (∑ i : Fin 3, ∑ j : Fin 3, star (f0 i) * M i j * e0 j) *
          star (∑ i : Fin 3, ∑ j : Fin 3, star (f0 i) * N i j * e0 j) := fun M N => by
      dsimp only [dec]; rw [hclass1, hclass1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        ρ, F, Matrix.of_apply, Fin.sum_univ_three, e0, f0,
        star_add, star_mul', star_one, star_neg,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    have hlift_mul : ∀ M N : Matrix (Fin 3) (Fin 3) ℂ, lift1 M * lift1 N = lift1 (M * N) := fun M N => by
      ext i j
      rw [Matrix.mul_apply]; dsimp only [lift1]; rw [Matrix.mul_apply]
      let e : (Fin 1 → Fin 3) ≃ Fin 3 :=
        { toFun := fun x => x 0, invFun := fun c _ => c,
          left_inv := fun x => by ext k; fin_cases k; rfl, right_inv := fun _ => rfl }
      exact Fintype.sum_equiv e (fun x => lift1 M i x * lift1 N x j)
        (fun k => M (i 0) k * N k (j 0)) (fun _ => rfl)
    have hlift_one : lift1 1 = (1 : HistOp 1 3) := by
      ext i j; simp only [lift1, Matrix.one_apply]
      have : i = j ↔ i 0 = j 0 := ⟨fun h => congrFun h 0, fun h => funext fun k => by fin_cases k; exact h⟩
      simp [this]
    have hlift_sub : ∀ M N : Matrix (Fin 3) (Fin 3) ℂ, lift1 (M - N) = lift1 M - lift1 N := fun _ _ => rfl
    have hlift_ct : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, (lift1 M)ᴴ = lift1 Mᴴ := fun _ => rfl
    have htr1 : (F * ρ).trace = 1 := by
      have : (F * ρ).trace = dec ρ F (lift1 1) (lift1 1) := by simp [dec, hclass1]
      rw [this, hdec1]; simp [Fin.sum_univ_three, e0, f0]
    have htr_ne : (F * ρ).trace ≠ 0 := by rw [htr1]; exact one_ne_zero
    have hAB : A * B = 0 := by
      dsimp only [A, B]; rw [hlift_mul]
      have : A0 * B0 = 0 := by
        rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [this]; rfl
    have hdec_AA : dec ρ F A A = 1 := by
      dsimp only [A]; rw [hdec1]; simp [A0, Fin.sum_univ_three, e0, f0]
    have hdec_BB : dec ρ F B B = 1 := by
      dsimp only [B]; rw [hdec1]; simp [B0, Fin.sum_univ_three, e0, f0]
    have hdec_AB : dec ρ F A B = 1 := by
      dsimp only [A, B]; rw [hdec1]; simp [A0, B0, Fin.sum_univ_three, e0, f0]
    have hdec_A_cA : dec ρ F A (1 - A) = 0 := by
      dsimp only [A]; rw [← hlift_one, ← hlift_sub, hdec1]; simp [A0, Fin.sum_univ_three, e0, f0]
    have hdec_cA_A : dec ρ F (1 - A) A = 0 := by
      rw [dec_conj_symm hρ_psd hF_psd, hdec_A_cA, star_zero]
    have hdec_B_cB : dec ρ F B (1 - B) = 0 := by
      dsimp only [B]; rw [← hlift_one, ← hlift_sub, hdec1]; simp [B0, Fin.sum_univ_three, e0, f0]
    have hdec_cB_B : dec ρ F (1 - B) B = 0 := by
      rw [dec_conj_symm hρ_psd hF_psd, hdec_B_cB, star_zero]
    have hdec_0_l : ∀ Y : HistOp 1 3, dec ρ F 0 Y = 0 := fun Y => by
      simp [dec, show classOp (0 : HistOp 1 3) = 0 by ext a b; simp [classOp]]
    have hdec_0_r : ∀ X : HistOp 1 3, dec ρ F X 0 = 0 := fun X => by
      simp [dec, show classOp (0 : HistOp 1 3) = 0 by ext a b; simp [classOp]]
    have hA_proj : Aᴴ = A ∧ A * A = A := by
      dsimp only [A]; rw [hlift_ct, hlift_mul]
      refine ⟨congrArg lift1 ?_, congrArg lift1 ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [A0]
      · rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [A0]
    have hB_proj : Bᴴ = B ∧ B * B = B := by
      dsimp only [B]; rw [hlift_ct, hlift_mul]
      refine ⟨congrArg lift1 ?_, congrArg lift1 ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [B0]
      · rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [B0]
    have hA_ne0 : A ≠ 0 := fun h0 => by
      have := congrFun (congrFun h0 (fun _ => 0)) (fun _ => 0); simp [A, lift1, A0] at this
    have hB_ne0 : B ≠ 0 := fun h0 => by
      have := congrFun (congrFun h0 (fun _ => 1)) (fun _ => 1); simp [B, lift1, B0] at this
    have hA_ne1 : A ≠ 1 := fun h1 => by
      have := congrFun (congrFun h1 (fun _ => 1)) (fun _ => 1); simp [A, lift1, A0] at this
    have hB_ne1 : B ≠ 1 := fun h1 => by
      have := congrFun (congrFun h1 (fun _ => 0)) (fun _ => 0); simp [B, lift1, B0] at this
    let W0 : World 1 3 ρ F :=
      { carrier := {0, 1}
        proj := by rintro P (rfl | rfl) <;> simp
        comm := by rintro P (rfl | rfl) Q (rfl | rfl) <;> simp
        one_mem := by simp
        compl_mem := by rintro P (rfl | rfl) <;> simp
        mul_mem := by rintro P (rfl | rfl) Q (rfl | rfl) <;> simp
        consistent := by
          rintro P (rfl | rfl) Q (rfl | rfl) h
          · exact hdec_0_l 0
          · exact hdec_0_l 1
          · exact hdec_0_r 1
          · exfalso; exact one_ne_zero (α := HistOp 1 3) (by simpa using h) }
    let W1 : World 1 3 ρ F := mkAtomWorld A hA_proj hA_ne0 hA_ne1 hdec_0_l hdec_0_r hdec_A_cA hdec_cA_A
    let W2 : World 1 3 ρ F := mkAtomWorld B hB_proj hB_ne0 hB_ne1 hdec_0_l hdec_0_r hdec_B_cB hdec_cB_B
    have hprob1_eq : dec ρ F (1 : HistOp 1 3) 1 = 1 := by simp [dec, classOp_one, htr1]
    have hFA1 : Forces W1 (.atom A) :=
      ⟨by simp [W1, mkAtomWorld], by simp [prob, hdec_AA, hprob1_eq]⟩
    have hFB2 : Forces W2 (.atom B) :=
      ⟨by simp [W2, mkAtomWorld], by simp [prob, hdec_BB, hprob1_eq]⟩
    have hno_upper : ¬ ∃ W : World 1 3 ρ F, W1 ≤ W ∧ W2 ≤ W := by
      rintro ⟨W, h1, h2⟩
      have h0 := W.consistent A (h1 (by simp [W1, mkAtomWorld])) B (h2 (by simp [W2, mkAtomWorld])) hAB
      rw [hdec_AB] at h0; exact one_ne_zero h0
    have hW01 : W0 ≤ W1 := by rintro P (rfl | rfl) <;> simp [W1, mkAtomWorld]
    have hW02 : W0 ≤ W2 := by rintro P (rfl | rfl) <;> simp [W2, mkAtomWorld]
    have hnegA2 : Forces W2 (Form.atom A).neg := fun W' hW' hFA =>
      hno_upper ⟨W', fun P hP => by
        rcases hP with h | h | h | h <;> rw [h]
        · have : (0 : HistOp 1 3) = 1 - 1 := by abel
          rw [this]; exact W'.compl_mem 1 W'.one_mem
        · exact W'.one_mem
        · exact hFA.1
        · exact W'.compl_mem A hFA.1, hW'⟩
    refine ⟨ρ, F, A, B, W0, W1, W2, hρ_psd, hF_psd, htr_ne, hW01, hW02, hAB, hFA1, hFB2,
      hno_upper, hnegA2, ?_⟩
    rintro (hn | hnn)
    · exact hn W1 hW01 hFA1
    · exact hnn W2 hW02 hnegA2
