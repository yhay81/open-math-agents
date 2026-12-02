import OMAStatements.S_mo_482481
import Mathlib

/-!
Proof for MathOverflow 482481.

In the standard basis of matrix space, `ad_A = L_A - R_A` has the matrix `A ⊗ 1 - 1 ⊗ Aᵀ`.
Over `K` the characteristic polynomial of `A` splits, so `A` is triangularizable
(`P A Q = T` upper triangular with `P Q = Q P = 1`, by induction on `n` using an eigenvector).
Conjugating by `P ⊗ Qᵀ` turns `A ⊗ 1 - 1 ⊗ Aᵀ` into `T ⊗ 1 - 1 ⊗ Tᵀ`, which is upper triangular
for the order `(i, j) ↦ (i, -j)` with diagonal entries `T i i - T j j`; the diagonal of `T` is
the multiset of the `ev i`.
-/

open Matrix Polynomial

/-- Block diagonal `diag(1, N)`. -/
private noncomputable def ext1 {K : Type} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun i' => Fin.cases 0 (fun j' => N i' j') j) i

private theorem ext1_00 {K : Type} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) : ext1 N 0 0 = 1 := rfl
private theorem ext1_0s {K : Type} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    ext1 N 0 j.succ = 0 := rfl
private theorem ext1_s0 {K : Type} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    ext1 N i.succ 0 = 0 := rfl
private theorem ext1_ss {K : Type} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ext1 N i.succ j.succ = N i j := rfl

private theorem ext1_mul {K : Type} [Field K] {n : ℕ} (N₁ N₂ : Matrix (Fin n) (Fin n) K) :
    ext1 N₁ * ext1 N₂ = ext1 (N₁ * N₂) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, ext1_00, ext1_0s, ext1_s0, ext1_ss]

private theorem ext1_one {K : Type} [Field K] {n : ℕ} : ext1 (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  have h0 : ∀ j : Fin n, (0 : Fin (n + 1)) ≠ j.succ := fun j h => Fin.succ_ne_zero j h.symm
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [ext1_00, ext1_0s, ext1_s0, ext1_ss, Matrix.one_apply, Fin.succ_ne_zero, h0]

private theorem exists_eigenvector {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (l : K)
    (hl : (A.charpoly).eval l = 0) : ∃ v : Fin n → K, v ≠ 0 ∧ A *ᵥ v = l • v := by
  have hdet : (Matrix.scalar (Fin n) l - A).det = 0 := by
    rw [← hl, Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h; simp [charmatrix_apply_eq]
    · simp [charmatrix_apply_ne _ _ _ h, h]
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at h
  rw [← h]
  simp [Matrix.scalar_apply, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- An invertible matrix whose column `0` is a given nonzero vector. -/
private theorem exists_col0 {K : Type} [Field K] {n : ℕ} (v : Fin (n + 1) → K) (hv : v ≠ 0) :
    ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) K, IsUnit Q ∧ ∀ i, Q i 0 = v i := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  set σ := Equiv.swap (0 : Fin (n + 1)) k
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j => if j = 0 then v i else if i = σ j then 1 else 0
  refine ⟨Q, ?_, fun i => by simp [Q]⟩
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hlin : ∀ c : Fin (n + 1) → K, Q *ᵥ c = 0 → c = 0 := by
    intro c hc
    have hQ : ∀ i, (Q *ᵥ c) i = v i * c 0 + if i = k then 0 else c (σ i) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      simp only [if_true, Fin.succ_ne_zero, if_false]
      congr 1
      by_cases hik : i = k
      · rw [if_pos hik]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        · simp
        · intro h
          have h1 : σ i = j.succ := by rw [h, Equiv.swap_apply_self]
          have h2 : σ i = 0 := by rw [hik]; simp [σ]
          exact Fin.succ_ne_zero _ (h1.symm.trans h2)
      · rw [if_neg hik]
        have hσi : σ i ≠ 0 := by
          intro h
          have := congrArg σ h
          simp [σ] at this
          exact hik this
        obtain ⟨j0, hj0⟩ := Fin.exists_succ_eq.2 hσi
        rw [Finset.sum_eq_single j0]
        · rw [if_pos]
          · simp [hj0]
          · rw [hj0]; simp [σ]
        · intro j _ hj
          rw [if_neg]
          · simp
          · intro h
            apply hj
            apply Fin.succ_injective
            rw [hj0, h]; simp [σ]
        · simp
    have h0 : c 0 = 0 := by
      have := congrFun hc k
      rw [hQ, if_pos rfl, add_zero] at this
      simpa [hk] using this
    funext j
    by_cases hj : j = σ k
    · rw [hj]; simp [σ, h0]
    · have := congrFun hc (σ j)
      rw [hQ, h0, mul_zero, zero_add, if_neg, Equiv.swap_apply_self] at this
      · exact this
      · intro h; apply hj; rw [← h]; simp [σ]
  intro a b hab
  have := hlin (a - b) (by rw [Matrix.mulVec_sub, hab, sub_self])
  exact sub_eq_zero.1 this

private theorem charpoly_col0 {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h : ∀ i : Fin n, M i.succ 0 = 0) :
    M.charpoly = (X - C (M 0 0)) * (M.submatrix Fin.succ Fin.succ).charpoly := by
  rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∑ i : Fin n, (-1 : K[X]) ^ (i.succ : ℕ) * charmatrix M i.succ 0 *
      ((charmatrix M).submatrix i.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero i), h]
    simp
  rw [hz, add_zero, Fin.val_zero, pow_zero, one_mul, charmatrix_apply_eq, Fin.succAbove_zero]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [charmatrix_apply_eq]
  · rw [Matrix.submatrix_apply, charmatrix_apply_ne _ _ _ (fun h => hij (Fin.succ_injective _ h)),
      charmatrix_apply_ne _ _ _ hij]
    rfl

private theorem triangularize {K : Type} [Field K] : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (d : Fin n → K), A.charpoly = ∏ i, (X - C (d i)) →
    ∃ P Q : Matrix (Fin n) (Fin n) K, P * Q = 1 ∧ Q * P = 1 ∧ (P * A * Q).BlockTriangular id := by
  intro n
  induction n with
  | zero => intro A d _; exact ⟨1, 1, by simp, by simp, fun i => i.elim0⟩
  | succ n ih =>
  intro A d hA
  have hroot : A.charpoly.eval (d 0) = 0 := by
    rw [hA, Polynomial.eval_prod, Fin.prod_univ_succ]; simp
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector A (d 0) hroot
  obtain ⟨Q, hQ, hQ0⟩ := exists_col0 v hv0
  have hdet := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
  have hQQi : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have hQiQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdet
  set M := Q⁻¹ * A * Q with hMdef
  have e2 : Q *ᵥ Pi.single 0 1 = v := by
    ext i; simp [Matrix.mulVec_single, hQ0]
  have hcol : M *ᵥ Pi.single 0 1 = d 0 • Pi.single 0 1 := by
    rw [hMdef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e2, hv, Matrix.mulVec_smul, ← e2,
      Matrix.mulVec_mulVec, hQiQ, Matrix.one_mulVec]
  have hM0 : ∀ i, M i 0 = if i = 0 then d 0 else 0 := by
    intro i
    have := congrFun hcol i
    simp [Matrix.mulVec_single] at this
    rw [this]
    by_cases h : i = 0 <;> simp [h, Pi.single_apply]
  have hMs : ∀ i : Fin n, M i.succ 0 = 0 := fun i => by rw [hM0, if_neg (Fin.succ_ne_zero i)]
  have hcpM : M.charpoly = A.charpoly := by
    rw [hMdef, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hQQi,
      Matrix.mul_one]
  set B := M.submatrix Fin.succ Fin.succ
  have hB : B.charpoly = ∏ i : Fin n, (X - C (d i.succ)) := by
    have h1 := charpoly_col0 M hMs
    rw [hcpM, hA, Fin.prod_univ_succ, hM0, if_pos rfl] at h1
    exact (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero _) h1).symm
  obtain ⟨P', Q', h1, h2, h3⟩ := ih B (fun i => d i.succ) hB
  refine ⟨ext1 P' * Q⁻¹, Q * ext1 Q', ?_, ?_, ?_⟩
  · rw [show ext1 P' * Q⁻¹ * (Q * ext1 Q') = ext1 P' * (Q⁻¹ * Q) * ext1 Q' by
      simp only [Matrix.mul_assoc], hQiQ, Matrix.mul_one, ext1_mul, h1, ext1_one]
  · rw [show Q * ext1 Q' * (ext1 P' * Q⁻¹) = Q * (ext1 Q' * ext1 P') * Q⁻¹ by
      simp only [Matrix.mul_assoc], ext1_mul, h2, ext1_one, Matrix.mul_one, hQQi]
  · have e3 : ext1 P' * Q⁻¹ * A * (Q * ext1 Q') = ext1 P' * M * ext1 Q' := by
      simp only [hMdef, Matrix.mul_assoc]
    rw [e3]
    intro i j hij
    simp only [id] at hij
    induction i using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, ext1_00, ext1_0s, ext1_s0, ext1_ss, hMs]
      | succ j =>
        have hlt : j < i := Fin.succ_lt_succ_iff.1 hij
        have := h3 hlt
        refine Eq.trans ?_ this
        simp [Matrix.mul_apply, Fin.sum_univ_succ, ext1_00, ext1_0s, ext1_s0, ext1_ss, B]
private theorem stdBasis_repr' {F : Type} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (Matrix.stdBasis F (Fin n) (Fin n)).repr M (i, j) = M i j := by
  simp [Matrix.stdBasis]

private theorem toMatrix_ad {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    LinearMap.toMatrix (Matrix.stdBasis F (Fin n) (Fin n)) (Matrix.stdBasis F (Fin n) (Fin n))
      (LinearMap.mulLeft F A - LinearMap.mulRight F A) =
      Matrix.kroneckerMap (· * ·) A 1 - Matrix.kroneckerMap (· * ·) 1 A.transpose := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single, stdBasis_repr', Matrix.mul_apply,
    Matrix.single_apply, Matrix.one_apply, ite_and]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2, eq_comm]

private theorem charpoly_kron_sum {K : Type} [Field K] {n : ℕ} (T : Matrix (Fin n) (Fin n) K)
    (hT : T.BlockTriangular id) :
    (Matrix.kroneckerMap (· * ·) T 1 - Matrix.kroneckerMap (· * ·) 1 T.transpose).charpoly =
      ∏ x : Fin n × Fin n, (X - C (T x.1 x.1 - T x.2 x.2)) := by
  set M := Matrix.kroneckerMap (· * ·) T 1 - Matrix.kroneckerMap (· * ·) 1 T.transpose with hMd
  set e : Fin n × Fin n ≃ Fin (n * n) :=
    (Equiv.prodCongr (Equiv.refl _) Fin.revPerm).trans finProdFinEquiv
  have he : ∀ x : Fin n × Fin n, ((e x : Fin (n * n)) : ℕ) = (n - 1 - x.2) + n * x.1 := by
    intro x
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
      Fin.revPerm_apply, finProdFinEquiv_apply_val, id, Fin.val_rev]
    omega
  have hM : (reindex e e M).IsUpperTriangular := by
    intro p q hpq
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective p
    obtain ⟨⟨k, l⟩, rfl⟩ := e.surjective q
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    have hlt : ((e (k, l) : Fin (n * n)) : ℕ) < e (i, j) := hpq
    rw [he, he] at hlt
    simp only at hlt
    have hj : (j : ℕ) < n := j.isLt
    have hl : (l : ℕ) < n := l.isLt
    simp only [hMd, Matrix.sub_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply]
    rcases lt_trichotomy (k : ℕ) i with hki | hki | hki
    · have h1 : T i k = 0 := hT hki
      have h2 : i ≠ k := fun h => by rw [h] at hki; exact lt_irrefl _ hki
      simp [h1, h2]
    · have hik : i = k := Fin.ext hki.symm
      subst hik
      have hjl : (j : ℕ) < l := by omega
      have h1 : T l j = 0 := hT hjl
      have h2 : j ≠ l := fun h => by rw [h] at hjl; exact lt_irrefl _ hjl
      simp [h1, h2]
    · exfalso
      have : n * ((i : ℕ) + 1) ≤ n * k := Nat.mul_le_mul_left n hki
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  rw [← charpoly_reindex e M, charpoly_of_isUpperTriangular _ hM]
  exact Fintype.prod_equiv e.symm (fun p => X - C ((reindex e e M) p p))
    (fun x => X - C (T x.1 x.1 - T x.2 x.2))
    (fun p => by simp [hMd, kroneckerMap_apply, Matrix.one_apply])

private theorem main_K {K : Type} [Field K] {n : ℕ} (A' : Matrix (Fin n) (Fin n) K) (ev : Fin n → K)
    (h : A'.charpoly = ∏ i, (X - C (ev i))) :
    (Matrix.kroneckerMap (· * ·) A' 1 - Matrix.kroneckerMap (· * ·) 1 A'.transpose).charpoly =
      ∏ i, ∏ j, (X - C (ev i - ev j)) := by
  obtain ⟨P, Q, hPQ, hQP, hT⟩ := triangularize n A' ev h
  set T := P * A' * Q with hTd
  set U := Matrix.kroneckerMap (· * ·) P Q.transpose
  set V := Matrix.kroneckerMap (· * ·) Q P.transpose
  have hVU : V * U = 1 := by
    rw [← mul_kronecker_mul, hQP, ← transpose_mul, hQP, transpose_one, one_kronecker_one]
  have hconj : U * (Matrix.kroneckerMap (· * ·) A' 1 - Matrix.kroneckerMap (· * ·) 1 A'.transpose)
      * V = Matrix.kroneckerMap (· * ·) T 1 - Matrix.kroneckerMap (· * ·) 1 T.transpose := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul, hTd, transpose_mul, ← transpose_mul, hPQ, hQP,
      transpose_one, Matrix.mul_assoc]
  have hcp : (Matrix.kroneckerMap (· * ·) A' 1 -
      Matrix.kroneckerMap (· * ·) 1 A'.transpose).charpoly =
      (Matrix.kroneckerMap (· * ·) T 1 - Matrix.kroneckerMap (· * ·) 1 T.transpose).charpoly := by
    rw [← hconj, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, hVU, Matrix.mul_one]
  rw [hcp, charpoly_kron_sum T hT, Fintype.prod_prod_type]
  have hdiag : (Finset.univ.val.map fun i => T i i) = Finset.univ.val.map ev := by
    have h1 : T.charpoly = ∏ i, (X - C (T i i)) := charpoly_of_isUpperTriangular T hT
    have h2 : T.charpoly = A'.charpoly := by
      rw [hTd, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, hQP, Matrix.mul_one]
    have h3 : ∏ i, (X - C (T i i)) = ∏ i, (X - C (ev i)) := by rw [← h1, h2, h]
    have e : ∀ d : Fin n → K, ∏ i, (X - C (d i)) =
        ((Finset.univ.val.map d).map fun a => X - C a).prod := by
      intro d; rw [Multiset.map_map]; rfl
    have h4 := congrArg Polynomial.roots h3
    rw [e, e, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at h4
    exact h4
  have key : ∀ g : K → K[X], ∏ i, g (T i i) = ∏ i, g (ev i) := by
    intro g
    have e : ∀ d : Fin n → K, ∏ i, g (d i) = ((Finset.univ.val.map d).map g).prod := by
      intro d; rw [Multiset.map_map]; rfl
    rw [e, e, hdiag]
  rw [key (fun a => ∏ j, (X - C (a - T j j)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact key (fun b => X - C (ev i - b))

theorem OMA.solution : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev h
  rw [← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis F (Fin n) (Fin n)), toMatrix_ad,
    ← Matrix.charpoly_map]
  have hmap : (Matrix.kroneckerMap (· * ·) A 1 - Matrix.kroneckerMap (· * ·) 1 A.transpose).map
      (algebraMap F K) = Matrix.kroneckerMap (· * ·) (A.map (algebraMap F K)) 1 -
        Matrix.kroneckerMap (· * ·) 1 (A.map (algebraMap F K)).transpose := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.map_apply, Matrix.sub_apply, kroneckerMap_apply, Matrix.one_apply,
      Matrix.transpose_apply]
    rw [map_sub, map_mul, map_mul]
    split_ifs <;> simp
  rw [hmap]
  exact main_K (A.map (algebraMap F K)) ev (by rw [Matrix.charpoly_map]; exact h)
