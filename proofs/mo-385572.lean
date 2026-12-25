import OMAStatements.S_mo_385572
import Mathlib

open OMA.S_mo_385572

namespace OMA.P_mo_385572

private noncomputable def regQuotRep {G : Type} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] : FinMatRep G := by
  classical
  let e : (G ⧸ N) ≃ Fin (Fintype.card (G ⧸ N)) := Fintype.equivFin (G ⧸ N)
  refine ⟨Fintype.card (G ⧸ N),
    { toFun := fun g i j => if e.symm i = (g : G ⧸ N) * e.symm j then 1 else 0
      map_one' := by
        ext i j
        simp [Matrix.one_apply]
      map_mul' := fun g h => by
        ext i j
        change (if e.symm i = ((g * h : G) : G ⧸ N) * e.symm j then (1 : ℂ) else 0) =
          ∑ k : Fin (Fintype.card (G ⧸ N)),
            (if e.symm i = (g : G ⧸ N) * e.symm k then (1 : ℂ) else 0) *
            (if e.symm k = (h : G ⧸ N) * e.symm j then (1 : ℂ) else 0)
        have hsum :
            (∑ k : Fin (Fintype.card (G ⧸ N)),
              (if e.symm i = (g : G ⧸ N) * e.symm k then (1 : ℂ) else 0) *
              (if e.symm k = (h : G ⧸ N) * e.symm j then (1 : ℂ) else 0)) =
            if e.symm i = (g : G ⧸ N) * ((h : G ⧸ N) * e.symm j) then 1 else 0 := by
          rw [Finset.sum_eq_single (e ((h : G ⧸ N) * e.symm j))]
          · simp
          · intro k _ hk
            have hne : e.symm k ≠ (h : G ⧸ N) * e.symm j := fun he => hk (by rw [← he, e.apply_symm_apply])
            simp [hne]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [hsum, ← mul_assoc]
        rfl }⟩

private lemma toNormal_toSubcat {G : Type} [Group G] [Fintype G]
    (N : { N : Subgroup G // N.Normal }) : toNormal (toSubcat N).1 = N := by
  haveI : N.1.Normal := N.2
  apply Subtype.ext
  ext g
  constructor
  · intro hg
    let R := regQuotRep N.1
    have hR : R ∈ (toSubcat N).1 := by
      intro n hn
      ext i j
      classical
      change (if (Fintype.equivFin (G ⧸ N.1)).symm i =
          (n : G ⧸ N.1) * (Fintype.equivFin (G ⧸ N.1)).symm j then (1 : ℂ) else 0) =
        (1 : Matrix _ _ ℂ) i j
      have hn1 : (n : G ⧸ N.1) = 1 := (QuotientGroup.eq_one_iff n).mpr hn
      rw [hn1, one_mul, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (Fintype.equivFin (G ⧸ N.1)).symm i ≠ (Fintype.equivFin (G ⧸ N.1)).symm j :=
          fun he => hij ((Fintype.equivFin (G ⧸ N.1)).symm.injective he)
        rw [if_neg hne, if_neg hij]
    have hg1 : R.rep g = 1 := hg R hR
    classical
    let e := Fintype.equivFin (G ⧸ N.1)
    have hent := congrFun (congrFun hg1 (e (g : G ⧸ N.1))) (e 1)
    change (if e.symm (e (g : G ⧸ N.1)) = (g : G ⧸ N.1) * e.symm (e 1) then (1 : ℂ) else 0) =
      (1 : Matrix _ _ ℂ) (e (g : G ⧸ N.1)) (e 1) at hent
    simp only [Equiv.symm_apply_apply, mul_one, ite_true, Matrix.one_apply] at hent
    by_cases heq : e (g : G ⧸ N.1) = e 1
    · exact (QuotientGroup.eq_one_iff g).mp (e.injective heq)
    · rw [if_neg heq] at hent; exact absurd hent one_ne_zero
  · intro hg V hV
    exact hV g hg

private def repTrace {G : Type} [Group G] (V : FinMatRep G) (g : G) : ℂ :=
  (V.rep g).trace

private lemma repTrace_directSum {G : Type} [Group G] (V W : FinMatRep G) (g : G) :
    repTrace (directSumRep V W) g = repTrace V g + repTrace W g := by
  change (∑ i : Fin (V.dim + W.dim),
    Matrix.fromBlocks (V.rep g) 0 0 (W.rep g) (finSumFinEquiv.symm i) (finSumFinEquiv.symm i)) =
    (∑ i : Fin V.dim, V.rep g i i) + (∑ i : Fin W.dim, W.rep g i i)
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp [Fintype.sum_sum_type]

private lemma repTrace_tensor {G : Type} [Group G] (V W : FinMatRep G) (g : G) :
    repTrace (tensorRep V W) g = repTrace V g * repTrace W g := by
  change (∑ i : Fin (V.dim * W.dim),
    V.rep g (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).1 *
    W.rep g (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).2) =
    (∑ i : Fin V.dim, V.rep g i i) * (∑ j : Fin W.dim, W.rep g j j)
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

private lemma repTrace_dual {G : Type} [Group G] (V : FinMatRep G) (g : G) :
    repTrace (dualRep V) g = repTrace V g⁻¹ := by
  change (V.rep g⁻¹).transpose.trace = (V.rep g⁻¹).trace
  exact Matrix.trace_transpose _

private lemma repTrace_trivial {G : Type} [Group G] (g : G) :
    repTrace (trivialRep G) g = 1 := by
  change (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = 1
  simp

private def tensorPow {G : Type} [Group G] (U : FinMatRep G) : ℕ → FinMatRep G
  | 0 => trivialRep G
  | n + 1 => tensorRep (tensorPow U n) U

private lemma tensorPow_mem {G : Type} [Group G] {C : Set (FinMatRep G)}
    (hC : IsTannakianSubcat C) {U : FinMatRep G} (hU : U ∈ C) :
    ∀ n : ℕ, tensorPow U n ∈ C
  | 0 => hC.1
  | n + 1 => hC.2.2.2.2.2 _ _ (tensorPow_mem hC hU n) hU

private lemma repTrace_tensorPow {G : Type} [Group G] (U : FinMatRep G) (g : G) :
    ∀ n : ℕ, repTrace (tensorPow U n) g = (repTrace U g) ^ n
  | 0 => by simp [tensorPow, repTrace_trivial]
  | n + 1 => by simp [tensorPow, repTrace_tensor, repTrace_tensorPow U g n, pow_succ]

-- Weyl unitary trick: every FinMatRep G is conjugate to a unitary representation
open scoped ComplexOrder in
private lemma exists_unitary_conj {G : Type} [Group G] [Fintype G] (W : FinMatRep G) :
    ∃ (R Rinv : Matrix (Fin W.dim) (Fin W.dim) ℂ),
      R * Rinv = 1 ∧ Rinv * R = 1 ∧
      ∀ g : G, (R * W.rep g * Rinv).conjTranspose * (R * W.rep g * Rinv) = 1 ∧
               (R * W.rep g * Rinv).conjTranspose = R * W.rep g⁻¹ * Rinv := by
  let B : Matrix (Fin W.dim) (Fin W.dim) ℂ :=
    ∑ h : G, (W.rep h).conjTranspose * W.rep h
  have hB_pos : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [B, Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    · have hterm : ∀ h : G,
          star x ⬝ᵥ ((W.rep h).conjTranspose * W.rep h).mulVec x =
            ∑ i : Fin W.dim, (Complex.normSq ((W.rep h).mulVec x i) : ℂ) := by
        intro h
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
        simp only [dotProduct, Pi.star_apply, star_star, Complex.star_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
      rw [show star x ⬝ᵥ B.mulVec x =
        ∑ h : G, ∑ i : Fin W.dim, (Complex.normSq ((W.rep h).mulVec x i) : ℂ) by
          simp only [B, Matrix.sum_mulVec, dotProduct_sum, hterm]]
      simp only [← Complex.ofReal_sum]
      exact_mod_cast (show (0 : ℝ) < ∑ h : G, ∑ i : Fin W.dim, Complex.normSq ((W.rep h).mulVec x i) by
        have hnn : ∀ h ∈ (Finset.univ : Finset G),
            0 ≤ ∑ i : Fin W.dim, Complex.normSq ((W.rep h).mulVec x i) :=
          fun h _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn (Finset.mem_univ (1 : G)))
        rw [map_one, Matrix.one_mulVec]
        obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
          by_contra hall; push Not at hall; exact hx (funext hall)
        exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
          (Finset.single_le_sum (f := fun i => Complex.normSq (x i))
            (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀)))
  have hB_inv : ∀ g : G, (W.rep g).conjTranspose * B * W.rep g = B := by
    intro g
    have hstep : ∀ h : G,
        (W.rep g).conjTranspose * ((W.rep h).conjTranspose * W.rep h) * W.rep g =
          (W.rep (h * g)).conjTranspose * W.rep (h * g) := fun h => by
      rw [map_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    calc (W.rep g).conjTranspose * B * W.rep g
        = ∑ h : G, (W.rep g).conjTranspose * ((W.rep h).conjTranspose * W.rep h) * W.rep g := by
          simp only [B, Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ h : G, (W.rep (h * g)).conjTranspose * W.rep (h * g) :=
          Finset.sum_congr rfl fun h _ => hstep h
      _ = B := by
          exact Equiv.sum_comp (Equiv.mulRight g) (fun h => (W.rep h).conjTranspose * W.rep h)
  let hH := hB_pos.isHermitian
  let U : Matrix (Fin W.dim) (Fin W.dim) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  have hU_mul : U * U.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU_mul' : U.conjTranspose * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : B = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * U.conjTranspose := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
  have heig_pos : ∀ i : Fin W.dim, 0 < hH.eigenvalues i := fun i => hB_pos.eigenvalues_pos i
  let R : Matrix (Fin W.dim) (Fin W.dim) ℂ :=
    U * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) * U.conjTranspose
  let Rinv : Matrix (Fin W.dim) (Fin W.dim) ℂ :=
    U * Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ)) * U.conjTranspose
  have hRRinv : R * Rinv = 1 := by
    have hdiag :
        Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) *
          Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      have hs : Real.sqrt (hH.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (heig_pos i))
      exact_mod_cast mul_inv_cancel₀ hs
    calc R * Rinv
        = U * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) *
            (U.conjTranspose * U) *
            Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ)) *
            U.conjTranspose := by simp only [R, Rinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ))) *
            U.conjTranspose := by rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hU_mul]
  have hRinvR : Rinv * R = 1 := by
    have hdiag :
        Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ)) *
          Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      have hs : Real.sqrt (hH.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (heig_pos i))
      exact_mod_cast inv_mul_cancel₀ hs
    calc Rinv * R
        = U * Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ)) *
            (U.conjTranspose * U) *
            Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) *
            U.conjTranspose := by simp only [R, Rinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ))) *
            U.conjTranspose := by rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hU_mul]
  have hRR : R * R = B := by
    have hdiag :
        Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) *
          Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) =
          Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      exact_mod_cast Real.mul_self_sqrt (le_of_lt (heig_pos i))
    calc R * R
        = U * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) *
            (U.conjTranspose * U) *
            Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) *
            U.conjTranspose := by simp only [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ))) *
            U.conjTranspose := by rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = B := by rw [hdiag, ← hspec]
  have hRh : R.conjTranspose = R := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    simp [Matrix.diagonal_apply]
  have hRinvh : Rinv.conjTranspose = Rinv := by
    simp only [Rinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    simp [Matrix.diagonal_apply]
  refine ⟨R, Rinv, hRRinv, hRinvR, fun g => ?_⟩
  have hunit : (R * W.rep g * Rinv).conjTranspose * (R * W.rep g * Rinv) = 1 := by
    calc (R * W.rep g * Rinv).conjTranspose * (R * W.rep g * Rinv)
        = Rinv * (W.rep g).conjTranspose * (R * R) * W.rep g * Rinv := by
          simp only [Matrix.conjTranspose_mul, hRh, hRinvh, Matrix.mul_assoc]
      _ = Rinv * ((W.rep g).conjTranspose * B * W.rep g) * Rinv := by
          rw [hRR]; simp only [Matrix.mul_assoc]
      _ = Rinv * (R * R) * Rinv := by rw [hB_inv g, hRR]
      _ = (Rinv * R) * (R * Rinv) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRinvR, hRRinv, mul_one]
  refine ⟨hunit, ?_⟩
  have hmul : (R * W.rep g * Rinv) * (R * W.rep g⁻¹ * Rinv) = 1 := by
    calc (R * W.rep g * Rinv) * (R * W.rep g⁻¹ * Rinv)
        = R * W.rep g * (Rinv * R) * W.rep g⁻¹ * Rinv := by simp only [Matrix.mul_assoc]
      _ = R * (W.rep g * W.rep g⁻¹) * Rinv := by rw [hRinvR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one, Matrix.mul_one, hRRinv]
  calc (R * W.rep g * Rinv).conjTranspose
      = (R * W.rep g * Rinv).conjTranspose * ((R * W.rep g * Rinv) * (R * W.rep g⁻¹ * Rinv)) := by
        rw [hmul, Matrix.mul_one]
    _ = ((R * W.rep g * Rinv).conjTranspose * (R * W.rep g * Rinv)) * (R * W.rep g⁻¹ * Rinv) := by
        simp only [Matrix.mul_assoc]
    _ = R * W.rep g⁻¹ * Rinv := by rw [hunit, Matrix.one_mul]

private lemma repTrace_sym_props {G : Type} [Group G] [Fintype G] (W : FinMatRep G) :
    ∀ g : G,
      repTrace (dualRep W) g = star (repTrace W g) ∧
      -(W.dim : ℝ) ≤ (repTrace W g).re ∧
      (repTrace W g).re ≤ (W.dim : ℝ) ∧
      ((repTrace W g).re = (W.dim : ℝ) → W.rep g = 1) := by
  obtain ⟨R, Rinv, hRRinv, hRinvR, hU⟩ := exists_unitary_conj W
  intro g
  set Q := R * W.rep g * Rinv with hQ_def
  obtain ⟨hQ_unit, hQ_inv⟩ := hU g
  have htr_eq : repTrace W g = Q.trace := by
    simp only [repTrace, hQ_def]
    rw [Matrix.trace_mul_comm (R * W.rep g) Rinv, ← Matrix.mul_assoc, hRinvR, Matrix.one_mul]
  have htr_inv : repTrace (dualRep W) g = star (repTrace W g) := by
    rw [repTrace_dual, htr_eq]
    have h1 : (W.rep g⁻¹).trace = (R * W.rep g⁻¹ * Rinv).trace := by
      rw [Matrix.trace_mul_comm (R * W.rep g⁻¹) Rinv, ← Matrix.mul_assoc, hRinvR, Matrix.one_mul]
    change (W.rep g⁻¹).trace = _
    rw [h1, ← hQ_inv, Matrix.trace_conjTranspose]
  have hcol : ∀ i : Fin W.dim, ∑ j : Fin W.dim, Complex.normSq (Q j i) = 1 := by
    intro i
    have hii := congrFun (congrFun hQ_unit i) i
    rw [← hQ_def] at hii
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hii
    have hsum : (∑ j : Fin W.dim, star (Q j i) * Q j i) =
        ((∑ j : Fin W.dim, Complex.normSq (Q j i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    rw [hsum] at hii
    exact_mod_cast hii
  have hdiag_bd : ∀ i : Fin W.dim, -1 ≤ (Q i i).re ∧ (Q i i).re ≤ 1 := by
    intro i
    have hns : Complex.normSq (Q i i) ≤ 1 := by
      calc Complex.normSq (Q i i)
          ≤ ∑ j : Fin W.dim, Complex.normSq (Q j i) :=
            Finset.single_le_sum (f := fun j => Complex.normSq (Q j i))
              (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        _ = 1 := hcol i
    have hre2 : (Q i i).re ^ 2 ≤ 1 := by
      have : Complex.normSq (Q i i) = (Q i i).re ^ 2 + (Q i i).im ^ 2 := by
        simp [Complex.normSq_apply]; ring
      nlinarith [sq_nonneg (Q i i).im]
    exact ⟨by nlinarith, by nlinarith⟩
  have hre_sum : (repTrace W g).re = ∑ i : Fin W.dim, (Q i i).re := by
    rw [htr_eq, Matrix.trace]
    exact Complex.re_sum _ _
  refine ⟨htr_inv, ?_, ?_, ?_⟩
  · rw [hre_sum]
    calc -(W.dim : ℝ) = ∑ _i : Fin W.dim, (-1 : ℝ) := by simp
      _ ≤ ∑ i : Fin W.dim, (Q i i).re := Finset.sum_le_sum fun i _ => (hdiag_bd i).1
  · rw [hre_sum]
    calc ∑ i : Fin W.dim, (Q i i).re
        ≤ ∑ _i : Fin W.dim, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hdiag_bd i).2
      _ = (W.dim : ℝ) := by simp
  · intro heq
    rw [hre_sum] at heq
    have hall_re : ∀ i : Fin W.dim, (Q i i).re = 1 := by
      have hdiff : ∑ i : Fin W.dim, (1 - (Q i i).re) = 0 := by
        rw [Finset.sum_sub_distrib, heq]; simp
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin W.dim)), 0 ≤ 1 - (Q i i).re :=
        fun i _ => sub_nonneg.mpr (hdiag_bd i).2
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff i (Finset.mem_univ i)
      linarith
    have hQ1 : Q = 1 := by
      ext j i
      have hns_i : Complex.normSq (Q i i) = 1 + (Q i i).im ^ 2 := by
        simp [Complex.normSq_apply, hall_re i]; ring
      have hrest : ∑ k ∈ Finset.univ.erase i, Complex.normSq (Q k i) +
          (1 + (Q i i).im ^ 2) = 1 := by
        rw [← hns_i, Finset.sum_erase_add _ _ (Finset.mem_univ i), hcol i]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase i, Complex.normSq (Q k i) :=
        Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
      have him0 : (Q i i).im = 0 := by nlinarith [sq_nonneg (Q i i).im]
      by_cases hji : j = i
      · subst hji
        rw [Matrix.one_apply_eq]
        exact Complex.ext (hall_re j) him0
      · rw [Matrix.one_apply_ne hji]
        have hsum0 : ∑ k ∈ Finset.univ.erase i, Complex.normSq (Q k i) = 0 := by
          nlinarith [sq_nonneg (Q i i).im]
        have hj0 : Complex.normSq (Q j i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp
            hsum0 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        exact Complex.normSq_eq_zero.mp hj0
    calc W.rep g = Rinv * (R * W.rep g * Rinv) * R := by
          simp only [Matrix.mul_assoc, hRinvR, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hRinvR, Matrix.one_mul]
      _ = Rinv * 1 * R := by rw [← hQ_def, hQ1]
      _ = 1 := by rw [Matrix.mul_one, hRinvR]

private lemma directSum_ker_left {G : Type} [Group G] (V W : FinMatRep G) {g : G}
    (h : (directSumRep V W).rep g = 1) : V.rep g = 1 := by
  ext i j
  have hent := congrFun (congrFun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
  change Matrix.fromBlocks (V.rep g) 0 0 (W.rep g)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) =
    (1 : Matrix (Fin (V.dim + W.dim)) (Fin (V.dim + W.dim)) ℂ)
      (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) at hent
  simpa [Matrix.one_apply] using hent

private lemma directSum_ker_right {G : Type} [Group G] (V W : FinMatRep G) {g : G}
    (h : (directSumRep V W).rep g = 1) : W.rep g = 1 := by
  ext i j
  have hent := congrFun (congrFun h (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
  change Matrix.fromBlocks (V.rep g) 0 0 (W.rep g)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) =
    (1 : Matrix (Fin (V.dim + W.dim)) (Fin (V.dim + W.dim)) ℂ)
      (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) at hent
  simpa [Matrix.one_apply] using hent

private lemma exists_faithful_mod_ker {G : Type} [Group G] [Fintype G]
    (C : { C : Set (FinMatRep G) // IsTannakianSubcat C }) :
    ∃ W ∈ C.1, ∀ g : G, W.rep g = 1 ↔ g ∈ (toNormal C.1).1 := by
  classical
  let s : Finset G := Finset.univ.filter (fun g => g ∉ (toNormal C.1).1)
  have hbuild : ∀ t : Finset G, t ⊆ s →
      ∃ W ∈ C.1, ∀ g ∈ t, W.rep g ≠ 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨trivialRep G, C.2.1, fun g hg => absurd hg (Finset.notMem_empty g)⟩
    | @insert a t' ha ih =>
      intro hsub
      obtain ⟨W', hW'C, hW'⟩ := ih (Finset.Subset.trans (Finset.subset_insert a t') hsub)
      have ha_not : a ∉ (toNormal C.1).1 := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self a t'))).2
      have hex : ∃ V ∈ C.1, V.rep a ≠ 1 := by
        by_contra hall; push Not at hall; exact ha_not hall
      obtain ⟨V, hVC, hVa⟩ := hex
      refine ⟨directSumRep V W', C.2.2.2.2.2.1 V W' hVC hW'C, ?_⟩
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg'
      · intro h1; exact hVa (directSum_ker_left V W' h1)
      · intro h1; exact hW' g hg' (directSum_ker_right V W' h1)
  obtain ⟨W, hWC, hW⟩ := hbuild s (Finset.Subset.refl s)
  refine ⟨W, hWC, fun g => ⟨fun h1 => ?_, fun hg => hg W hWC⟩⟩
  by_contra hnot
  exact hW g (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hnot⟩) h1

-- Burnside's theorem for simple reps factoring through G / N
private lemma simple_mem_of_ker {G : Type} [Group G] [Fintype G]
    (C : { C : Set (FinMatRep G) // IsTannakianSubcat C })
    {W : FinMatRep G} (hWC : W ∈ C.1)
    (hWker : ∀ g : G, W.rep g = 1 ↔ g ∈ (toNormal C.1).1)
    {V : FinMatRep G} (hVker : ∀ n ∈ (toNormal C.1).1, V.rep n = 1)
    (hVpos : 0 < V.dim)
    (hVsimple : ∀ S : Submodule ℂ (Fin V.dim → ℂ),
      (∀ g v, v ∈ S → (V.rep g).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤) :
    V ∈ C.1 := by
  classical
  obtain ⟨hC_triv, _, hC_quot, hC_dual, hC_sum, _⟩ := C.2
  let N := (toNormal C.1).1
  let U : FinMatRep G := directSumRep (trivialRep G) (directSumRep W (dualRep W))
  have hUC : U ∈ C.1 := hC_sum _ _ hC_triv (hC_sum _ _ hWC (hC_dual _ hWC))
  let c : ℝ := 1 + 2 * (W.dim : ℝ)
  have hc_pos : 0 < c := by positivity
  have hU_real : ∀ g : G, repTrace U g = ((1 + 2 * (repTrace W g).re : ℝ) : ℂ) := by
    intro g
    obtain ⟨hd, _, _, _⟩ := repTrace_sym_props W g
    rw [show repTrace U g = 1 + (repTrace W g + star (repTrace W g)) by
      simp [U, repTrace_directSum, repTrace_trivial, hd]]
    apply Complex.ext
    · simp; ring
    · simp
  have hU_bound : ∀ g : G, g ∉ N → |1 + 2 * (repTrace W g).re| < c := by
    intro g hg
    obtain ⟨_, hlo, hhi, heq⟩ := repTrace_sym_props W g
    have hlt : (repTrace W g).re < (W.dim : ℝ) :=
      lt_of_le_of_ne hhi (fun h => hg ((hWker g).mp (heq h)))
    rw [abs_lt]
    exact ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hU_on_N : ∀ g ∈ N, 1 + 2 * (repTrace W g).re = c := by
    intro g hg
    have h1 : W.rep g = 1 := (hWker g).mpr hg
    simp [c, repTrace, h1, Matrix.trace_one]
  -- If for some n there is a nonzero G-equivariant map U^⊗n → V, simplicity makes it surjective
  by_contra hV_not
  have horth : ∀ n : ℕ, ∑ g : G, repTrace V g * (repTrace U g) ^ n = 0 := by
    intro n
    let T := tensorPow U n
    have hTC : T ∈ C.1 := tensorPow_mem C.2 hUC n
    have hzero_avg : ∀ M : Matrix (Fin V.dim) (Fin T.dim) ℂ,
        ∑ g : G, V.rep g * M * T.rep g⁻¹ = 0 := by
      intro M
      set A : Matrix (Fin V.dim) (Fin T.dim) ℂ := ∑ g : G, V.rep g * M * T.rep g⁻¹
      have hA_eq : ∀ h : G, ∀ v : Fin T.dim → ℂ,
          A.mulVec ((T.rep h).mulVec v) = (V.rep h).mulVec (A.mulVec v) := by
        intro h v
        have hmat : A * T.rep h = V.rep h * A := by
          simp only [A, Matrix.sum_mul, Matrix.mul_sum]
          rw [← Equiv.sum_comp (Equiv.mulLeft h)]
          refine Finset.sum_congr rfl fun g _ => ?_
          change V.rep (h * g) * M * T.rep (h * g)⁻¹ * T.rep h =
            V.rep h * (V.rep g * M * T.rep g⁻¹)
          rw [mul_inv_rev, map_mul, map_mul]
          simp only [Matrix.mul_assoc]
          have : T.rep h⁻¹ * T.rep h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
          rw [this, Matrix.mul_one]
        rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec]
      by_contra hAne
      have hfrange_ne : LinearMap.range A.mulVecLin ≠ ⊥ := by
        intro hbot
        apply hAne
        ext j k
        have hmem : A.mulVec (Pi.single k 1) ∈ LinearMap.range A.mulVecLin :=
          ⟨Pi.single k 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        have := congrFun hmem j
        simpa [Matrix.mulVec_single] using this
      have hinv : ∀ g v, v ∈ LinearMap.range A.mulVecLin →
          (V.rep g).mulVec v ∈ LinearMap.range A.mulVecLin := by
        rintro g _ ⟨w, rfl⟩
        exact ⟨(T.rep g).mulVec w, hA_eq g w⟩
      have htop : LinearMap.range A.mulVecLin = ⊤ :=
        (hVsimple _ hinv).resolve_left hfrange_ne
      have hsurj : Function.Surjective A.mulVecLin := LinearMap.range_eq_top.mp htop
      exact hV_not (hC_quot V T hTC ⟨A.mulVecLin, hsurj, hA_eq⟩)
    have hent_sum : ∀ (j : Fin V.dim) (k : Fin T.dim),
        ∑ g : G, V.rep g j j * T.rep g⁻¹ k k = 0 := by
      intro j k
      have h0 := congrFun (congrFun (hzero_avg (Matrix.single j k 1)) j) k
      simp only [Matrix.sum_apply, Matrix.zero_apply] at h0
      convert h0 using 1
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · intro y _ hy; simp [Ne.symm hy]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    have htr_sum : ∑ g : G, repTrace V g * repTrace T g⁻¹ = 0 := by
      simp only [repTrace, Matrix.trace, Matrix.diag_apply]
      calc ∑ g : G, (∑ j : Fin V.dim, V.rep g j j) * (∑ k : Fin T.dim, T.rep g⁻¹ k k)
          = ∑ g : G, ∑ j : Fin V.dim, ∑ k : Fin T.dim, V.rep g j j * T.rep g⁻¹ k k := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        _ = ∑ j : Fin V.dim, ∑ k : Fin T.dim, ∑ g : G, V.rep g j j * T.rep g⁻¹ k k := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = 0 := by simp [hent_sum]
    have hU_even : ∀ g : G, repTrace U g⁻¹ = repTrace U g := by
      intro g
      rw [hU_real g⁻¹, hU_real g]
      have hd := (repTrace_sym_props W g).1
      rw [repTrace_dual] at hd
      rw [hd]
      simp
    convert htr_sum using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [repTrace_tensorPow, hU_even g]
  -- Split sum into N and Nᶜ, divide by c^n, take n → ∞
  let S_N : Finset G := Finset.univ.filter (fun g => g ∈ N)
  let S_C : Finset G := Finset.univ.filter (fun g => g ∉ N)
  have hsplit : ∀ n : ℕ,
      ((S_N.card : ℝ) * (V.dim : ℝ)) ≤
        ∑ g ∈ S_C, ‖repTrace V g‖ * (|1 + 2 * (repTrace W g).re| / c) ^ n := by
    intro n
    have h0 := horth n
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g => g ∈ N)] at h0
    have hpartN :
        ∑ g ∈ S_N, repTrace V g * (repTrace U g) ^ n =
          ((S_N.card : ℝ) * (V.dim : ℝ) * c ^ n : ℝ) := by
      have : ∀ g ∈ S_N, repTrace V g * (repTrace U g) ^ n =
          ((V.dim : ℝ) * c ^ n : ℝ) := by
        intro g hg
        have hgN : g ∈ N := (Finset.mem_filter.mp hg).2
        rw [hU_real g, hU_on_N g hgN]
        simp [repTrace, hVker g hgN, Matrix.trace_one]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    have heq : ((S_N.card : ℝ) * (V.dim : ℝ) * c ^ n : ℝ) =
        - ∑ g ∈ S_C, repTrace V g * (repTrace U g) ^ n := by
      exact eq_neg_of_add_eq_zero_left (by rwa [hpartN] at h0)
    have hnorm : (S_N.card : ℝ) * (V.dim : ℝ) * c ^ n ≤
        ∑ g ∈ S_C, ‖repTrace V g‖ * |1 + 2 * (repTrace W g).re| ^ n := by
      have h1 : ‖(((S_N.card : ℝ) * (V.dim : ℝ) * c ^ n : ℝ) : ℂ)‖ =
          (S_N.card : ℝ) * (V.dim : ℝ) * c ^ n := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (S_N.card : ℝ) * (V.dim : ℝ) * c ^ n
          = ‖- ∑ g ∈ S_C, repTrace V g * (repTrace U g) ^ n‖ := by rw [← heq, h1]
        _ = ‖∑ g ∈ S_C, repTrace V g * (repTrace U g) ^ n‖ := norm_neg _
        _ ≤ ∑ g ∈ S_C, ‖repTrace V g * (repTrace U g) ^ n‖ := norm_sum_le _ _
        _ = ∑ g ∈ S_C, ‖repTrace V g‖ * |1 + 2 * (repTrace W g).re| ^ n := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [norm_mul, norm_pow, hU_real g, Complex.norm_real, Real.norm_eq_abs]
    have hc_pow_pos : 0 < c ^ n := pow_pos hc_pos n
    calc (S_N.card : ℝ) * (V.dim : ℝ)
        = ((S_N.card : ℝ) * (V.dim : ℝ) * c ^ n) / c ^ n := by
          field_simp [ne_of_gt hc_pow_pos]
      _ ≤ (∑ g ∈ S_C, ‖repTrace V g‖ * |1 + 2 * (repTrace W g).re| ^ n) / c ^ n :=
          div_le_div_of_nonneg_right hnorm (le_of_lt hc_pow_pos)
      _ = ∑ g ∈ S_C, ‖repTrace V g‖ * (|1 + 2 * (repTrace W g).re| / c) ^ n := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [div_pow, mul_div_assoc]
  have htend : Filter.Tendsto
      (fun n : ℕ => ∑ g ∈ S_C, ‖repTrace V g‖ * (|1 + 2 * (repTrace W g).re| / c) ^ n)
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _g ∈ S_C, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum S_C fun g hg => ?_
    have hgnot : g ∉ N := (Finset.mem_filter.mp hg).2
    have hlt1 : |1 + 2 * (repTrace W g).re| / c < 1 := (div_lt_one hc_pos).mpr (hU_bound g hgnot)
    have hnn : 0 ≤ |1 + 2 * (repTrace W g).re| / c := div_nonneg (abs_nonneg _) (le_of_lt hc_pos)
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1).const_mul ‖repTrace V g‖
  have hle0 : (S_N.card : ℝ) * (V.dim : ℝ) ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hsplit)
  have hcard_pos : 0 < S_N.card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, N.one_mem⟩⟩
  have hpos : 0 < (S_N.card : ℝ) * (V.dim : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hcard_pos) (Nat.cast_pos.mpr hVpos)
  linarith

-- Maschke averaging complement for a G-invariant subspace
private lemma exists_invariant_compl {G : Type} [Group G] [Fintype G]
    (V : FinMatRep G) (S : Submodule ℂ (Fin V.dim → ℂ))
    (hS : ∀ g v, v ∈ S → (V.rep g).mulVec v ∈ S) :
    ∃ T : Submodule ℂ (Fin V.dim → ℂ),
      IsCompl S T ∧ ∀ g v, v ∈ T → (V.rep g).mulVec v ∈ T := by
  obtain ⟨T₀, hT₀⟩ := Submodule.exists_isCompl S
  let p : (Fin V.dim → ℂ) →ₗ[ℂ] (Fin V.dim → ℂ) :=
    (S.subtype).comp (Submodule.projectionOnto S T₀ hT₀)
  have hp_mem : ∀ v, p v ∈ S := fun v => (Submodule.projectionOnto S T₀ hT₀ v).2
  have hp_fix : ∀ v ∈ S, p v = v := fun v hv => by
    change ((Submodule.projectionOnto S T₀ hT₀ (⟨v, hv⟩ : S) : S) : Fin V.dim → ℂ) = v
    rw [Submodule.projectionOnto_apply_left hT₀ ⟨v, hv⟩]
  let q : (Fin V.dim → ℂ) →ₗ[ℂ] (Fin V.dim → ℂ) :=
    ((Fintype.card G : ℂ)⁻¹) •
      ∑ g : G, (V.rep g).mulVecLin.comp (p.comp (V.rep g⁻¹).mulVecLin)
  have hq_apply : ∀ v, q v =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (V.rep g).mulVec (p ((V.rep g⁻¹).mulVec v)) := by
    intro v; simp [q]
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq_mem : ∀ v, q v ∈ S := by
    intro v; rw [hq_apply]
    exact S.smul_mem _ (S.sum_mem fun g _ => hS g _ (hp_mem _))
  have hq_fix : ∀ v ∈ S, q v = v := by
    intro v hv; rw [hq_apply]
    have hterm : ∀ g : G, (V.rep g).mulVec (p ((V.rep g⁻¹).mulVec v)) = v := fun g => by
      rw [hp_fix _ (hS g⁻¹ v hv), Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one,
          Matrix.one_mulVec]
    rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  have hq_eq : ∀ h v, q ((V.rep h).mulVec v) = (V.rep h).mulVec (q v) := by
    intro h v; rw [hq_apply, hq_apply]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft h)]
    refine Finset.sum_congr rfl fun g _ => ?_
    change (V.rep (h * g)).mulVec (p ((V.rep (h * g)⁻¹).mulVec ((V.rep h).mulVec v))) =
      (V.rep h).mulVec ((V.rep g).mulVec (p ((V.rep g⁻¹).mulVec v)))
    rw [mul_inv_rev, map_mul, map_mul]
    simp only [Matrix.mulVec_mulVec]
    congr 2
    rw [Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
  refine ⟨LinearMap.ker q, ?_, ?_⟩
  · constructor
    · rw [disjoint_iff]
      ext v; simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_bot]
      exact ⟨fun ⟨hS', h0⟩ => by rwa [hq_fix v hS'] at h0, fun h => by subst h; simp⟩
    · rw [codisjoint_iff]
      ext v; simp only [Submodule.mem_top, iff_true]
      have hdecomp : v = q v + (v - q v) := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup (hq_mem v) (by
        rw [LinearMap.mem_ker, map_sub, hq_fix (q v) (hq_mem v), sub_self])
  · intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hq_eq, hv, Matrix.mulVec_zero]

private lemma toSubcat_toNormal {G : Type} [Group G] [Fintype G]
    (C : { C : Set (FinMatRep G) // IsTannakianSubcat C }) :
    toSubcat (toNormal C.1) = C := by
  apply Subtype.ext
  ext V
  refine ⟨?_, fun hV g hg => hg V hV⟩
  obtain ⟨W, hWC, hWker⟩ := exists_faithful_mod_ker C
  suffices h : ∀ d : ℕ, ∀ U : FinMatRep G, U.dim = d →
      (∀ n ∈ (toNormal C.1).1, U.rep n = 1) → U ∈ C.1 from h V.dim V rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro U hUd hUker
    obtain ⟨hC_triv, hC_sub, _, _, hC_sum, _⟩ := C.2
    by_cases hd0 : d = 0
    · subst hd0
      haveI : Subsingleton (Fin U.dim → ℂ) := by
        rw [hUd]; infer_instance
      exact hC_sub U (trivialRep G) hC_triv
        ⟨0, fun _ _ _ => Subsingleton.elim _ _, fun _ _ => by simp⟩
    · have hUpos : 0 < U.dim := by omega
      by_cases hsimp : ∀ S : Submodule ℂ (Fin U.dim → ℂ),
          (∀ g v, v ∈ S → (U.rep g).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤
      · exact simple_mem_of_ker C hWC hWker hUker hUpos hsimp
      · push_neg at hsimp
        obtain ⟨S, hSinv, hSneBot, hSneTop⟩ := hsimp
        obtain ⟨T, hST, hTinv⟩ := exists_invariant_compl U S hSinv
        let a := Module.finrank ℂ S
        let b := Module.finrank ℂ T
        have hab : a + b = U.dim := by
          have := Submodule.finrank_sup_add_finrank_inf_eq S T
          rw [hST.sup_eq_top, hST.inf_eq_bot, finrank_top, finrank_bot, add_zero,
              Module.finrank_fin_fun] at this
          exact this.symm
        have ha_pos : 0 < a := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hSneBot)
        have hTneBot : T ≠ ⊥ := by
          intro hbot; apply hSneTop
          have := hST.sup_eq_top; rwa [hbot, sup_bot_eq] at this
        have hb_pos : 0 < b := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hTneBot)
        let eS : (Fin a → ℂ) ≃ₗ[ℂ] S := (Module.finBasis ℂ S).equivFun.symm
        let eT : (Fin b → ℂ) ≃ₗ[ℂ] T := (Module.finBasis ℂ T).equivFun.symm
        let US_lin (g : G) : (Fin a → ℂ) →ₗ[ℂ] (Fin a → ℂ) :=
          eS.symm.toLinearMap.comp <|
            (LinearMap.restrict (U.rep g).mulVecLin (fun v hv => hSinv g v hv)).comp eS.toLinearMap
        let UT_lin (g : G) : (Fin b → ℂ) →ₗ[ℂ] (Fin b → ℂ) :=
          eT.symm.toLinearMap.comp <|
            (LinearMap.restrict (U.rep g).mulVecLin (fun v hv => hTinv g v hv)).comp eT.toLinearMap
        let US : FinMatRep G :=
          ⟨a, { toFun := fun g => LinearMap.toMatrix' (US_lin g)
                map_one' := by
                  have : US_lin 1 = LinearMap.id := by
                    apply LinearMap.ext; intro x; apply eS.injective; ext j
                    simp [US_lin]
                  rw [this, LinearMap.toMatrix'_id]
                map_mul' := fun g h => by
                  have : US_lin (g * h) = (US_lin g).comp (US_lin h) := by
                    apply LinearMap.ext; intro x; apply eS.injective; ext j
                    simp only [US_lin, LinearMap.comp_apply, LinearEquiv.coe_coe,
                      LinearEquiv.apply_symm_apply, LinearMap.restrict_apply,
                      Matrix.mulVecLin_apply, map_mul]
                    exact (congrFun (Matrix.mulVec_mulVec (eS x) (U.rep g) (U.rep h)) j).symm
                  rw [this, LinearMap.toMatrix'_comp] }⟩
        let UT : FinMatRep G :=
          ⟨b, { toFun := fun g => LinearMap.toMatrix' (UT_lin g)
                map_one' := by
                  have : UT_lin 1 = LinearMap.id := by
                    apply LinearMap.ext; intro x; apply eT.injective; ext j
                    simp [UT_lin]
                  rw [this, LinearMap.toMatrix'_id]
                map_mul' := fun g h => by
                  have : UT_lin (g * h) = (UT_lin g).comp (UT_lin h) := by
                    apply LinearMap.ext; intro x; apply eT.injective; ext j
                    simp only [UT_lin, LinearMap.comp_apply, LinearEquiv.coe_coe,
                      LinearEquiv.apply_symm_apply, LinearMap.restrict_apply,
                      Matrix.mulVecLin_apply, map_mul]
                    exact (congrFun (Matrix.mulVec_mulVec (eT x) (U.rep g) (U.rep h)) j).symm
                  rw [this, LinearMap.toMatrix'_comp] }⟩
        have hUS_ker : ∀ n ∈ (toNormal C.1).1, US.rep n = 1 := by
          intro n hn
          have hlin : US_lin n = LinearMap.id := by
            apply LinearMap.ext; intro x; apply eS.injective; ext j
            simp [US_lin, hUker n hn]
          change LinearMap.toMatrix' (US_lin n) = 1
          rw [hlin, LinearMap.toMatrix'_id]
        have hUT_ker : ∀ n ∈ (toNormal C.1).1, UT.rep n = 1 := by
          intro n hn
          have hlin : UT_lin n = LinearMap.id := by
            apply LinearMap.ext; intro x; apply eT.injective; ext j
            simp [UT_lin, hUker n hn]
          change LinearMap.toMatrix' (UT_lin n) = 1
          rw [hlin, LinearMap.toMatrix'_id]
        have hUS_mem : US ∈ C.1 := ih a (by omega) US rfl hUS_ker
        have hUT_mem : UT ∈ C.1 := ih b (by omega) UT rfl hUT_ker
        have hDS_mem : directSumRep US UT ∈ C.1 := hC_sum US UT hUS_mem hUT_mem
        -- Embed U into directSumRep US UT via the inverse of (x, y) ↦ eS x + eT y
        let f_sum : (Fin (a + b) → ℂ) →ₗ[ℂ] (Fin U.dim → ℂ) :=
          { toFun := fun v =>
              (eS (fun i => v (finSumFinEquiv (Sum.inl i))) : Fin U.dim → ℂ) +
              (eT (fun j => v (finSumFinEquiv (Sum.inr j))) : Fin U.dim → ℂ)
            map_add' := fun u v => by
              have h1 : (fun i => (u + v) (finSumFinEquiv (Sum.inl i))) =
                  (fun i => u (finSumFinEquiv (Sum.inl i))) +
                  (fun i => v (finSumFinEquiv (Sum.inl i))) := rfl
              have h2 : (fun j => (u + v) (finSumFinEquiv (Sum.inr j))) =
                  (fun j => u (finSumFinEquiv (Sum.inr j))) +
                  (fun j => v (finSumFinEquiv (Sum.inr j))) := rfl
              rw [h1, h2, map_add, map_add]; simp only [Submodule.coe_add]; abel
            map_smul' := fun c v => by
              have h1 : (fun i => (c • v) (finSumFinEquiv (Sum.inl i))) =
                  c • (fun i => v (finSumFinEquiv (Sum.inl i))) := rfl
              have h2 : (fun j => (c • v) (finSumFinEquiv (Sum.inr j))) =
                  c • (fun j => v (finSumFinEquiv (Sum.inr j))) := rfl
              rw [h1, h2, map_smul, map_smul]; simp only [Submodule.coe_smul, smul_add]; rfl }
        have hf_bij : Function.Bijective f_sum := by
          constructor
          · intro u v h
            have hsub : f_sum (u - v) = 0 := by rw [map_sub, h, sub_self]
            have hmem :
                (eS (fun i => (u - v) (finSumFinEquiv (Sum.inl i))) : Fin U.dim → ℂ) ∈ S ⊓ T := by
              refine ⟨(eS _).2, ?_⟩
              have heq : (eS (fun i => (u - v) (finSumFinEquiv (Sum.inl i))) : Fin U.dim → ℂ) =
                  -(eT (fun j => (u - v) (finSumFinEquiv (Sum.inr j))) : Fin U.dim → ℂ) :=
                eq_neg_of_add_eq_zero_left hsub
              rw [heq]; exact T.neg_mem (eT _).2
            rw [hST.inf_eq_bot, Submodule.mem_bot] at hmem
            have hS0 : (fun i => (u - v) (finSumFinEquiv (Sum.inl i))) = 0 :=
              eS.injective (Subtype.ext (by simpa using hmem))
            have hT0 : (fun j => (u - v) (finSumFinEquiv (Sum.inr j))) = 0 :=
              eT.injective (Subtype.ext (by
                have hfs : (eS (fun i => (u - v) (finSumFinEquiv (Sum.inl i))) : Fin U.dim → ℂ) +
                  (eT (fun j => (u - v) (finSumFinEquiv (Sum.inr j))) : Fin U.dim → ℂ) = 0 := hsub
                rw [hmem, zero_add] at hfs; simpa using hfs))
            ext k
            have hk := finSumFinEquiv.apply_symm_apply k
            rw [← hk]
            cases finSumFinEquiv.symm k with
            | inl i => exact sub_eq_zero.mp (congrFun hS0 i)
            | inr j => exact sub_eq_zero.mp (congrFun hT0 j)
          · intro w
            have hw : w ∈ S ⊔ T := by rw [hST.sup_eq_top]; trivial
            obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hw
            let u : Fin (a + b) → ℂ := fun k =>
              match finSumFinEquiv.symm k with
              | Sum.inl i => eS.symm ⟨s, hs⟩ i
              | Sum.inr j => eT.symm ⟨t, ht⟩ j
            refine ⟨u, ?_⟩
            change (eS (fun i => u (finSumFinEquiv (Sum.inl i))) : Fin U.dim → ℂ) +
              (eT (fun j => u (finSumFinEquiv (Sum.inr j))) : Fin U.dim → ℂ) = s + t
            have h1 : (fun i => u (finSumFinEquiv (Sum.inl i))) = eS.symm ⟨s, hs⟩ := by
              funext i; simp [u]
            have h2 : (fun j => u (finSumFinEquiv (Sum.inr j))) = eT.symm ⟨t, ht⟩ := by
              funext j; simp [u]
            rw [h1, h2, eS.apply_symm_apply, eT.apply_symm_apply]
        let eSum := LinearEquiv.ofBijective f_sum hf_bij
        have hf_eq : ∀ g v, f_sum (((directSumRep US UT).rep g).mulVec v) =
            (U.rep g).mulVec (f_sum v) := by
          intro g v
          have hL : (fun i => ((directSumRep US UT).rep g).mulVec v (finSumFinEquiv (Sum.inl i))) =
              US_lin g (fun i => v (finSumFinEquiv (Sum.inl i))) := by
            have := congrFun (LinearMap.toMatrix'_mulVec (US_lin g) (fun i => v (finSumFinEquiv (Sum.inl i))))
            ext i
            rw [← this i]
            change (∑ k : Fin (a + b),
              Matrix.fromBlocks (LinearMap.toMatrix' (US_lin g)) 0 0 (LinearMap.toMatrix' (UT_lin g))
                (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv.symm k) * v k) =
              ∑ x : Fin a, LinearMap.toMatrix' (US_lin g) i x * v (finSumFinEquiv (Sum.inl x))
            rw [← Equiv.sum_comp finSumFinEquiv]
            simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
          have hR : (fun j => ((directSumRep US UT).rep g).mulVec v (finSumFinEquiv (Sum.inr j))) =
              UT_lin g (fun j => v (finSumFinEquiv (Sum.inr j))) := by
            have := congrFun (LinearMap.toMatrix'_mulVec (UT_lin g) (fun j => v (finSumFinEquiv (Sum.inr j))))
            ext j
            rw [← this j]
            change (∑ k : Fin (a + b),
              Matrix.fromBlocks (LinearMap.toMatrix' (US_lin g)) 0 0 (LinearMap.toMatrix' (UT_lin g))
                (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) (finSumFinEquiv.symm k) * v k) =
              ∑ x : Fin b, LinearMap.toMatrix' (UT_lin g) j x * v (finSumFinEquiv (Sum.inr x))
            rw [← Equiv.sum_comp finSumFinEquiv]
            simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
              Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
          change (eS (fun i => ((directSumRep US UT).rep g).mulVec v (finSumFinEquiv (Sum.inl i))) : Fin U.dim → ℂ) +
              (eT (fun j => ((directSumRep US UT).rep g).mulVec v (finSumFinEquiv (Sum.inr j))) : Fin U.dim → ℂ) =
            (U.rep g).mulVec ((eS (fun i => v (finSumFinEquiv (Sum.inl i))) : Fin U.dim → ℂ) +
              (eT (fun j => v (finSumFinEquiv (Sum.inr j))) : Fin U.dim → ℂ))
          rw [hL, hR, Matrix.mulVec_add]
          simp [US_lin, UT_lin]; rfl
        have hsub_rep : IsSubrep U (directSumRep US UT) :=
          ⟨eSum.symm.toLinearMap, eSum.symm.injective, fun g v => by
            apply eSum.injective
            have := hf_eq g (eSum.symm v)
            change eSum (eSum.symm ((U.rep g).mulVec v)) =
              f_sum (((directSumRep US UT).rep g).mulVec (eSum.symm v))
            rw [eSum.apply_symm_apply]
            change (U.rep g).mulVec v = f_sum (((directSumRep US UT).rep g).mulVec (eSum.symm v))
            rw [this]
            change (U.rep g).mulVec v = (U.rep g).mulVec (eSum (eSum.symm v))
            rw [eSum.apply_symm_apply]⟩
        exact hC_sub U (directSumRep US UT) hDS_mem hsub_rep

end OMA.P_mo_385572

theorem OMA.solution : type_of% @OMA.S_mo_385572.main := by
  intro G _ _
  refine ⟨OMA.P_mo_385572.toNormal_toSubcat, OMA.P_mo_385572.toSubcat_toNormal, ?_⟩
  intro N₁ N₂
  constructor
  · intro hle V hV n hn
    exact hV n (hle hn)
  · intro hsub g hg
    have hmem : g ∈ (OMA.S_mo_385572.toNormal (OMA.S_mo_385572.toSubcat N₂).1).1 := by
      intro V hV
      exact (show g ∈ (OMA.S_mo_385572.toNormal (OMA.S_mo_385572.toSubcat N₁).1).1 by
        rw [OMA.P_mo_385572.toNormal_toSubcat N₁]; exact hg) V (hsub hV)
    rwa [OMA.P_mo_385572.toNormal_toSubcat N₂] at hmem
