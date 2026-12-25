import OMAStatements.S_mo_267043
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267043.main := by
  intro R A _ _ _ D
  constructor
  · intro u a
    have hmul : (u : A) * (↑u⁻¹ : A) = 1 := u.mul_inv
    have h0 : D ((u : A) * (↑u⁻¹ : A)) = 0 := by rw [hmul, D.map_one_eq_zero]
    rw [D.leibniz] at h0
    have hdu : (u : A) * D (↑u⁻¹ : A) = -(↑u⁻¹ : A) * D (u : A) := by
      simp only [smul_eq_mul] at h0
      linear_combination h0
    rw [D.leibniz]
    simp only [smul_eq_mul]
    calc (u : A) * ((↑u⁻¹ : A) * D a + a * D (↑u⁻¹ : A))
        = ((u : A) * (↑u⁻¹ : A)) * D a + ((u : A) * D (↑u⁻¹ : A)) * a := by ring
      _ = 1 * D a + (-(↑u⁻¹ : A) * D (u : A)) * a := by rw [hmul, hdu]
      _ = D a - (↑u⁻¹ : A) * D (u : A) * a := by ring
  · intro n
    induction n with
    | zero => intro a b; simp
    | succ n ih =>
      intro a b
      rw [Function.iterate_succ_apply', ih a b, map_sum]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          D (Nat.choose n k • (D^[k] a * D^[n - k] b)) =
            Nat.choose n k • (D^[k + 1] a * D^[n - k] b) +
            Nat.choose n k • (D^[k] a * D^[n - k + 1] b) := by
        intro k _
        rw [map_nsmul, D.leibniz]
        simp only [smul_eq_mul, nsmul_add, Function.iterate_succ_apply']
        rw [add_comm]
        congr 2 <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hshift1 : ∑ k ∈ Finset.range (n + 2), Nat.choose (n + 1) k • (D^[k] a * D^[n + 1 - k] b) =
          Nat.choose (n + 1) 0 • (D^[0] a * D^[n + 1] b) +
          ∑ k ∈ Finset.range (n + 1), Nat.choose (n + 1) (k + 1) • (D^[k + 1] a * D^[n - k] b) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
      rw [hshift1]
      rw [Finset.sum_range_succ' (fun k ↦ Nat.choose n k • (D^[k] a * D^[n - k + 1] b)) n]
      have hpas : ∀ k ∈ Finset.range n,
          Nat.choose (n + 1) (k + 1) • (D^[k + 1] a * D^[n - k] b) =
          Nat.choose n k • (D^[k + 1] a * D^[n - k] b) +
          Nat.choose n (k + 1) • (D^[k + 1] a * D^[n - k] b) := fun k _ ↦ by
        rw [Nat.choose_succ_succ, add_nsmul]
      rw [Finset.sum_range_succ (fun k ↦ Nat.choose n k • (D^[k + 1] a * D^[n - k] b)) n]
      rw [Finset.sum_range_succ (fun k ↦ Nat.choose (n + 1) (k + 1) • (D^[k + 1] a * D^[n - k] b)) n]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, one_nsmul,
        Function.iterate_zero_apply]
      have hsum_eq : ∑ k ∈ Finset.range n, Nat.choose (n + 1) (k + 1) • (D^[k + 1] a * D^[n - k] b) =
          ∑ k ∈ Finset.range n, Nat.choose n k • (D^[k + 1] a * D^[n - k] b) +
          ∑ k ∈ Finset.range n, Nat.choose n (k + 1) • (D^[k + 1] a * D^[n - k] b) := by
        rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib]
      rw [hsum_eq]
      have hsub : ∑ k ∈ Finset.range n, Nat.choose n (k + 1) • (D^[k + 1] a * D^[n - (k + 1) + 1] b) =
          ∑ k ∈ Finset.range n, Nat.choose n (k + 1) • (D^[k + 1] a * D^[n - k] b) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < n := Finset.mem_range.mp hk
        rw [show n - (k + 1) + 1 = n - k by omega]
      rw [hsub]
      abel
