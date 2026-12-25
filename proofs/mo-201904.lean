import OMAStatements.S_mo_201904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201904.main := by
  intro p hp _hodd
  dsimp only
  set rel : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ p - 1
  have hrel : OMA.S_mo_201904.cy p ^ 2 - OMA.S_mo_201904.cx p ^ p - 1 = 0 := by
    unfold OMA.S_mo_201904.cx OMA.S_mo_201904.cy
    change Ideal.Quotient.mk (Ideal.span {rel}) rel = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  set x := OMA.S_mo_201904.cx p
  set y := OMA.S_mo_201904.cy p
  have hfac : (y - 1) * (y + 1) = x ^ p := by linear_combination hrel
  set I : Ideal (OMA.S_mo_201904.curveRing p) := Ideal.span {x, y - 1}
  set J : Ideal (OMA.S_mo_201904.curveRing p) := Ideal.span {x, y + 1}
  have hhalf_eq : algebraMap ℚ (OMA.S_mo_201904.curveRing p) ((1 : ℚ) / 2) * algebraMap ℚ _ 2 = 1 := by
    rw [← map_mul]; norm_num
  have hcop : I ⊔ J = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : y - 1 ∈ I ⊔ J := Ideal.mem_sup_left (Ideal.subset_span (by simp))
    have h2 : y + 1 ∈ I ⊔ J := Ideal.mem_sup_right (Ideal.subset_span (by simp))
    have hdiff : algebraMap ℚ (OMA.S_mo_201904.curveRing p) 2 ∈ I ⊔ J := by
      have heq : (y + 1) - (y - 1) = algebraMap ℚ (OMA.S_mo_201904.curveRing p) 2 := by
        simp only [map_ofNat]; ring
      rw [← heq]
      exact (I ⊔ J).sub_mem h2 h1
    have hmul := (I ⊔ J).mul_mem_left (algebraMap ℚ (OMA.S_mo_201904.curveRing p) ((1 : ℚ) / 2)) hdiff
    rwa [hhalf_eq] at hmul
  have hmulIJ : I * J = Ideal.span {x} := by
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro a ha b hb
      rw [Ideal.mem_span_pair] at ha hb
      rcases ha with ⟨r1, r2, rfl⟩
      rcases hb with ⟨s1, s2, rfl⟩
      rw [Ideal.mem_span_singleton]
      rcases dvd_pow_self x hp.ne_zero with ⟨t, ht⟩
      refine ⟨r1 * x * s1 + r1 * (y + 1) * s2 + r2 * (y - 1) * s1 + r2 * s2 * t, ?_⟩
      linear_combination r2 * s2 * (hfac + ht)
    · rw [Ideal.span_singleton_le_iff_mem]
      have h1 : x * (y + 1) ∈ I * J := Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have h2 : (y - 1) * x ∈ I * J := Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have h2x : algebraMap ℚ (OMA.S_mo_201904.curveRing p) 2 * x ∈ I * J := by
        have heq : x * (y + 1) - (y - 1) * x = algebraMap ℚ (OMA.S_mo_201904.curveRing p) 2 * x := by
          simp only [map_ofNat]; ring
        rw [← heq]
        exact (I * J).sub_mem h1 h2
      have hmul := (I * J).mul_mem_left (algebraMap ℚ (OMA.S_mo_201904.curveRing p) ((1 : ℚ) / 2)) h2x
      rwa [← mul_assoc, hhalf_eq, one_mul] at hmul
  have hpow_le : ∀ (u : OMA.S_mo_201904.curveRing p) (k : ℕ),
      (Ideal.span {x, u}) ^ k ≤ Ideal.span {x ^ k, u} := by
    intro u k
    induction k with
    | zero =>
      simp only [pow_zero]
      rw [(Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (Set.mem_insert _ _))]
      exact le_top
    | succ k ih =>
      rw [pow_succ (Ideal.span {x, u}) k, Ideal.mul_le]
      intro a ha b hb
      have ha' := ih ha
      rw [Ideal.mem_span_pair] at ha' hb ⊢
      rcases ha' with ⟨r1, r2, rfl⟩
      rcases hb with ⟨s1, s2, rfl⟩
      refine ⟨r1 * s1, r1 * x ^ k * s2 + r2 * s1 * x + r2 * s2 * u, ?_⟩
      ring
  have hpow_eq : ∀ (u v : OMA.S_mo_201904.curveRing p),
      u * v = x ^ p → (v - u = algebraMap ℚ _ 2 ∨ u - v = algebraMap ℚ _ 2) →
      Ideal.span {u} = Ideal.span {x, u} ^ p := by
    intro u v huv hdiff_eq
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      have hc1 : IsCoprime (Ideal.span {v}) (Ideal.span {x, u}) := by
        rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
        have hv : v ∈ Ideal.span {v} ⊔ Ideal.span {x, u} := Ideal.mem_sup_left (Ideal.subset_span rfl)
        have hu : u ∈ Ideal.span {v} ⊔ Ideal.span {x, u} := Ideal.mem_sup_right (Ideal.subset_span (by simp))
        have h2 : algebraMap ℚ (OMA.S_mo_201904.curveRing p) 2 ∈ Ideal.span {v} ⊔ Ideal.span {x, u} := by
          rcases hdiff_eq with h1 | h1
          · rw [← h1]; exact (Ideal.span {v} ⊔ Ideal.span {x, u}).sub_mem hv hu
          · rw [← h1]; exact (Ideal.span {v} ⊔ Ideal.span {x, u}).sub_mem hu hv
        have hmul := (Ideal.span {v} ⊔ Ideal.span {x, u}).mul_mem_left (algebraMap ℚ _ ((1 : ℚ) / 2)) h2
        rwa [hhalf_eq] at hmul
      have hcop_p : Ideal.span {v} ⊔ Ideal.span {x, u} ^ p = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.mp hc1.pow_right
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hcop_p
      rcases hcop_p with ⟨w1, hw1, w2, hw2, hw⟩
      rw [Ideal.mem_span_singleton] at hw1
      rcases hw1 with ⟨r, rfl⟩
      set K : Ideal (OMA.S_mo_201904.curveRing p) := Ideal.span {x, u} ^ p
      have hxp : x ^ p ∈ K := Ideal.pow_mem_pow (Ideal.subset_span (by simp)) p
      have h1 : u * (v * r) ∈ K := by
        rw [← mul_assoc, huv]
        exact K.mul_mem_right r hxp
      have h2 : u * w2 ∈ K := K.mul_mem_left u hw2
      have heq : u * (v * r) + u * w2 = u := by
        calc u * (v * r) + u * w2 = u * (v * r + w2) := by ring
          _ = u * 1 := by rw [hw]
          _ = u := mul_one u
      have hsum : u * (v * r) + u * w2 ∈ K := K.add_mem h1 h2
      rwa [heq] at hsum
    · refine (hpow_le u p).trans ?_
      rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · change x ^ p ∈ Ideal.span {u}
        rw [Ideal.mem_span_singleton]
        exact ⟨v, huv.symm⟩
      · exact Ideal.subset_span rfl
  have hpowI : Ideal.span {y - 1} = I ^ p :=
    hpow_eq (y - 1) (y + 1) hfac (Or.inl (by simp only [map_ofNat]; ring))
  have hpowJ : Ideal.span {y + 1} = J ^ p :=
    hpow_eq (y + 1) (y - 1) (by rw [mul_comm, hfac]) (Or.inr (by simp only [map_ofNat]; ring))
  refine ⟨hfac, hcop, hmulIJ, hpowI, hpowJ, ?_, ?_, ?_, ?_⟩
  · intro htop
    let ev : OMA.S_mo_201904.curveRing p →+* ℚ :=
      Ideal.Quotient.lift (Ideal.span {rel}) (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1)) (by
        intro f hf
        rw [Ideal.mem_span_singleton] at hf
        rcases hf with ⟨g, rfl⟩
        simp [rel, zero_pow hp.ne_zero])
    have h1 : (1 : OMA.S_mo_201904.curveRing p) ∈ I := htop ▸ Submodule.mem_top
    have hzero : ev 1 = 0 := by
      have : I ≤ RingHom.ker ev := by
        rw [Ideal.span_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · change MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1) (MvPolynomial.X 0) = 0
          simp [MvPolynomial.eval_X]
        · change MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1) (MvPolynomial.X 1 - 1) = 0
          rw [map_sub, MvPolynomial.eval_X, map_one]; norm_num
      exact this h1
    simp at hzero
  · intro htop
    let ev : OMA.S_mo_201904.curveRing p →+* ℚ :=
      Ideal.Quotient.lift (Ideal.span {rel}) (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else -1)) (by
        intro f hf
        rw [Ideal.mem_span_singleton] at hf
        rcases hf with ⟨g, rfl⟩
        simp [rel, zero_pow hp.ne_zero])
    have h1 : (1 : OMA.S_mo_201904.curveRing p) ∈ J := htop ▸ Submodule.mem_top
    have hzero : ev 1 = 0 := by
      have : J ≤ RingHom.ker ev := by
        rw [Ideal.span_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · change MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else -1) (MvPolynomial.X 0) = 0
          simp [MvPolynomial.eval_X]
        · change MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else -1) (MvPolynomial.X 1 + 1) = 0
          rw [map_add, MvPolynomial.eval_X, map_one]; norm_num
      exact this h1
    simp at hzero
  · intro a b hab ha
    subst ha
    rw [zero_pow hp.ne_zero, zero_add] at hab
    have : (b - 1) * (b + 1) = 0 := by linear_combination hab
    rcases mul_eq_zero.mp this with h1 | h2
    · left; linarith
    · right; linarith
  · exact ⟨by simp [zero_pow hp.ne_zero], by simp [zero_pow hp.ne_zero], by norm_num⟩
