import OMAStatements.S_mo_204404
import Mathlib

open OMA.S_mo_204404

theorem OMA.solution : type_of% @OMA.S_mo_204404.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n η ηInv c hc1 hc2 hηsym hinv a b d
    have hcomm : frobMul ηInv c a b = frobMul ηInv c b a := by
      funext k
      unfold frobMul
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun m _ => ?_
      rw [hc1 j i m]; ring
    have htriple : ∀ x y z : Fin n → ℝ,
        metricPair η (frobMul ηInv c x y) z =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * y j * z k * c i j k := by
      intro x y z
      have hmul : ∀ m k : Fin n, ∑ l : Fin n, ηInv m l * η l k = if m = k then 1 else 0 := by
        intro m k
        have := congrFun (congrFun hinv m) k
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      calc metricPair η (frobMul ηInv c x y) z
          = ∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
              x i * y j * z k * c i j m * (ηInv m l * η l k) := by
              unfold metricPair frobMul
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
              simp_rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n, ∑ l : Fin n,
              x i * y j * z k * c i j m * (ηInv m l * η l k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x i * y j * z k * c i j k := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => ?_
              simp_rw [← Finset.mul_sum, hmul]
              simp
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * y j * z k * c i j k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have hsym_pair : ∀ x y : Fin n → ℝ, metricPair η x y = metricPair η y x := by
      intro x y
      unfold metricPair
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hηsym i j]; ring
    refine ⟨hcomm, htriple a b d, ?_⟩
    rw [htriple a b d, hsym_pair a (frobMul ηInv c b d), htriple b d a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hc1 j i k, hc2 j k i]; ring
  · intro n ηInv c hc1 hc2 _ hwdvv a b d
    funext k
    unfold frobMul
    have hL :
        (∑ p : Fin n, ∑ r : Fin n, ∑ q : Fin n,
            (∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n, a i * b j * c i j m * ηInv m p) *
            d r * c p r q * ηInv q k) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ q : Fin n,
            a i * b j * d r * (∑ m : Fin n, ∑ p : Fin n, c i j m * ηInv m p * c p r q) *
            ηInv q k := by
      have h1 : ∀ p r q : Fin n,
          (∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n, a i * b j * c i j m * ηInv m p) *
          d r * c p r q * ηInv q k =
          ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
            a i * b j * d r * (c i j m * ηInv m p * c p r q) * ηInv q k := by
        intro p r q
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun m _ => by ring
      simp_rw [h1]
      -- (p, r, q, i, j, m) -> (i, j, r, q, m, p)
      trans ∑ p : Fin n, ∑ r : Fin n, ∑ i : Fin n, ∑ q : Fin n, ∑ j : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c i j m * ηInv m p * c p r q) * ηInv q k
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
      trans ∑ p : Fin n, ∑ i : Fin n, ∑ r : Fin n, ∑ q : Fin n, ∑ j : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c i j m * ηInv m p * c p r q) * ηInv q k
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      trans ∑ i : Fin n, ∑ p : Fin n, ∑ r : Fin n, ∑ q : Fin n, ∑ j : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c i j m * ηInv m p * c p r q) * ηInv q k
      · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun i _ => ?_
      -- (p, r, q, j, m) -> (j, r, q, m, p)
      trans ∑ p : Fin n, ∑ r : Fin n, ∑ j : Fin n, ∑ q : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c i j m * ηInv m p * c p r q) * ηInv q k
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
      trans ∑ p : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ q : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c i j m * ηInv m p * c p r q) * ηInv q k
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      trans ∑ j : Fin n, ∑ p : Fin n, ∑ r : Fin n, ∑ q : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c i j m * ηInv m p * c p r q) * ηInv q k
      · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun j _ => ?_
      -- (p, r, q, m) -> (r, q, m, p)
      trans ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c i j m * ηInv m p * c p r q) * ηInv q k
      · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun r _ => ?_
      trans ∑ q : Fin n, ∑ p : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c i j m * ηInv m p * c p r q) * ηInv q k
      · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    have hR :
        (∑ i : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            a i * (∑ j : Fin n, ∑ r : Fin n, ∑ m : Fin n, b j * d r * c j r m * ηInv m p) *
            c i p q * ηInv q k) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ q : Fin n,
            a i * b j * d r * (∑ m : Fin n, ∑ p : Fin n, c j r m * ηInv m p * c p i q) *
            ηInv q k := by
      have h2 : ∀ i p q : Fin n,
          a i * (∑ j : Fin n, ∑ r : Fin n, ∑ m : Fin n, b j * d r * c j r m * ηInv m p) *
          c i p q * ηInv q k =
          ∑ j : Fin n, ∑ r : Fin n, ∑ m : Fin n,
            a i * b j * d r * (c j r m * ηInv m p * c p i q) * ηInv q k := by
        intro i p q
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun m _ => by rw [hc1 p i q]; ring
      simp_rw [h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      -- (p, q, j, r, m) -> (j, r, q, m, p)
      trans ∑ p : Fin n, ∑ j : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c j r m * ηInv m p * c p i q) * ηInv q k
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      trans ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c j r m * ηInv m p * c p i q) * ηInv q k
      · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun j _ => ?_
      trans ∑ p : Fin n, ∑ r : Fin n, ∑ q : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c j r m * ηInv m p * c p i q) * ηInv q k
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      trans ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c j r m * ηInv m p * c p i q) * ηInv q k
      · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun r _ => ?_
      trans ∑ q : Fin n, ∑ p : Fin n, ∑ m : Fin n,
          a i * b j * d r * (c j r m * ηInv m p * c p i q) * ηInv q k
      · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hwdvv i j r q]
  · intro q
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [cp1Metric, Matrix.mul_apply, Fin.sum_univ_two]
    · intro i j k l
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [cp1Metric, cp1Tensor, Fin.sum_univ_two]
    · intro a
      funext k
      fin_cases k <;> simp [frobMul, cp1Metric, cp1Tensor, Fin.sum_univ_two]
    · funext k
      fin_cases k <;> simp [frobMul, cp1Metric, cp1Tensor, Fin.sum_univ_two]
