import OMAStatements.S_arxiv_1805_03603
import Mathlib

-- Problem: det P_m = (-1)^(mn) det Q_m (arXiv 1805.03603, Proposition 3.2)
-- Upstream: formal-conjectures statements/arxiv-1805.03603.lean (declaration
-- OMA.S_arxiv_1805_03603.main)
-- With T(X) = [[X, 1], [1, 0]] and V(X) = [[0, 1], [1, -X]] = T(X)⁻¹, the product
-- M = T(A 0) ⋯ T(A (m-1)) has top-left block P_m, its inverse V(A (m-1)) ⋯ V(A 0) has
-- bottom-right block Q_m, and det T(X) = (-1)^n. Jacobi's complementary minor identity
-- det M * det (M⁻¹)₂₂ = det M₁₁ gives the claim.

namespace OMA.Parxiv180503603

open Matrix OMA.S_arxiv_1805_03603

variable {K : Type*} [Field K] {n : ℕ}

/-- `T X = [[X, 1], [1, 0]]`. -/
def T (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks X 1 1 0

/-- `V X = [[0, 1], [1, -X]]`, the inverse of `T X`. -/
def V (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks 0 1 1 (-X)

/-- `T (A 0) * T (A 1) * ⋯ * T (A (m-1))`. -/
def prodT : (ℕ → Matrix (Fin n) (Fin n) K) → ℕ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K
  | _, 0 => 1
  | A, m + 1 => T (A 0) * prodT (fun i => A (i + 1)) m

/-- `V (A (m-1)) * ⋯ * V (A 0)`. -/
def prodV : (ℕ → Matrix (Fin n) (Fin n) K) → ℕ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K
  | _, 0 => 1
  | A, m + 1 => prodV (fun i => A (i + 1)) m * V (A 0)

/-- `P_{m-1}`, with `P_{-1} = 0`. -/
def Pp (A : ℕ → Matrix (Fin n) (Fin n) K) : ℕ → Matrix (Fin n) (Fin n) K
  | 0 => 0
  | m + 1 => P A m

/-- `Q_{m-1}` of the shifted sequence, with value `0` for `m = 0`. -/
def Qp (A : ℕ → Matrix (Fin n) (Fin n) K) : ℕ → Matrix (Fin n) (Fin n) K
  | 0 => 0
  | m + 1 => Q (fun i => A (i + 1)) m

theorem prodT_succ (m : ℕ) : ∀ A : ℕ → Matrix (Fin n) (Fin n) K,
    prodT A (m + 1) = prodT A m * T (A m) := by
  induction m with
  | zero => intro A; simp [prodT]
  | succ m ih =>
    intro A
    show T (A 0) * prodT (fun i => A (i + 1)) (m + 1) =
      T (A 0) * prodT (fun i => A (i + 1)) m * T (A (m + 1))
    rw [ih, mul_assoc]

theorem prodT_blocks (A : ℕ → Matrix (Fin n) (Fin n) K) (m : ℕ) :
    ∃ c d, prodT A m = fromBlocks (P A m) (Pp A m) c d := by
  induction m with
  | zero => exact ⟨0, 1, by simp [prodT, P, Pp, fromBlocks_one]⟩
  | succ m ih =>
    obtain ⟨c, d, h⟩ := ih
    have hP : P A (m + 1) = P A m * A m + Pp A m := by
      cases m with
      | zero => simp [P, Pp]
      | succ k => rfl
    refine ⟨c * A m + d, c, ?_⟩
    rw [prodT_succ, h, T, fromBlocks_multiply, hP]
    simp [Pp]

theorem prodV_blocks (m : ℕ) : ∀ A : ℕ → Matrix (Fin n) (Fin n) K,
    ∃ a b, prodV A m = fromBlocks a b (Qp A m) (Q A m) := by
  induction m with
  | zero => intro A; exact ⟨1, 0, by simp [prodV, Q, Qp, fromBlocks_one]⟩
  | succ m ih =>
    intro A
    obtain ⟨a, b, h⟩ := ih (fun i => A (i + 1))
    have hQ : Q A (m + 1) = Qp (fun i => A (i + 1)) m - Q (fun i => A (i + 1)) m * A 0 := by
      cases m with
      | zero => simp [Q, Qp]
      | succ k =>
        show -Q (fun i => A (i + 1)) (k + 1) * A 0 + Q (fun i => A (i + 2)) k = _
        simp only [Qp, neg_mul]
        abel
    refine ⟨b, a - b * A 0, ?_⟩
    show prodV (fun i => A (i + 1)) m * V (A 0) = _
    rw [h, V, fromBlocks_multiply, hQ]
    simp [Qp, sub_eq_add_neg]

theorem T_mul_V (X : Matrix (Fin n) (Fin n) K) : T X * V X = 1 := by
  simp [T, V, fromBlocks_multiply, ← fromBlocks_one]

theorem prod_inv (m : ℕ) : ∀ A : ℕ → Matrix (Fin n) (Fin n) K, prodT A m * prodV A m = 1 := by
  induction m with
  | zero => intro A; simp [prodT, prodV]
  | succ m ih =>
    intro A
    show T (A 0) * prodT (fun i => A (i + 1)) m * (prodV (fun i => A (i + 1)) m * V (A 0)) = 1
    rw [mul_assoc, ← mul_assoc (prodT _ m), ih, one_mul, T_mul_V]

theorem det_T (X : Matrix (Fin n) (Fin n) K) : (T X).det = (-1) ^ n := by
  have e : T X = fromBlocks 1 X 0 1 * fromBlocks 1 1 0 1 * fromBlocks 1 0 (-1) 1 *
      fromBlocks 1 1 0 1 * fromBlocks (-1) 0 0 (1 : Matrix (Fin n) (Fin n) K) := by
    simp only [T, fromBlocks_multiply]
    simp
  simp only [e, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_neg, det_one,
    Fintype.card_fin]
  ring

theorem det_prodT (m : ℕ) : ∀ A : ℕ → Matrix (Fin n) (Fin n) K,
    (prodT A m).det = (-1) ^ (m * n) := by
  induction m with
  | zero => intro A; simp [prodT]
  | succ m ih =>
    intro A
    show (T (A 0) * prodT (fun i => A (i + 1)) m).det = _
    rw [det_mul, det_T, ih, add_mul, one_mul, pow_add, mul_comm]

theorem compl_minor {a b c d a' b' c' d' : Matrix (Fin n) (Fin n) K}
    (h : fromBlocks a b c d * fromBlocks a' b' c' d' = 1) :
    (fromBlocks a b c d).det * d'.det = a.det := by
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h
  obtain ⟨-, h2, -, h4⟩ := h
  have e : fromBlocks a b c d * fromBlocks 1 b' 0 d' = fromBlocks a 0 c 1 := by
    rw [fromBlocks_multiply]
    simp [h2, h4]
  have := congrArg det e
  simpa only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul,
    mul_one] using this

end OMA.Parxiv180503603

open OMA.Parxiv180503603 OMA.S_arxiv_1805_03603 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_03603.main := by
  intro K _ n m A
  obtain ⟨c, d, hT⟩ := prodT_blocks A m
  obtain ⟨a, b, hV⟩ := prodV_blocks m A
  have hinv := prod_inv m A
  rw [hT, hV] at hinv
  have key := compl_minor hinv
  rw [← hT, det_prodT] at key
  exact key.symm
