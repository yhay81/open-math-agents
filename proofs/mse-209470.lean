import OMAStatements.S_mse_209470
import Mathlib

open OMA.S_mse_209470

private lemma rad_le_self {m : ℕ} (hm : 0 < m) : rad m ≤ m := by
  unfold rad
  exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma rad_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : rad (a * b) ≤ rad a * rad b := by
  unfold rad
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

private lemma rad_pow_le {a n : ℕ} (ha : 0 < a) (hn : 0 < n) : rad (a ^ n) ≤ a := by
  unfold rad
  rw [Nat.primeFactors_pow a hn.ne']
  exact Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

theorem OMA.solution : type_of% @OMA.S_mse_209470.main := by
  intro K hK abc x y z n hx hy hz hc hn hferm
  have hcop : Nat.Coprime (x ^ n) (y ^ n) := hc.pow n n
  have hpos_x : 0 < x ^ n := pow_pos hx n
  have hpos_y : 0 < y ^ n := pow_pos hy n
  have hpos_z : 0 < z ^ n := pow_pos hz n
  have habc := abc (x ^ n) (y ^ n) (z ^ n) hpos_x hpos_y hcop hferm
  have hrad : rad (x ^ n * y ^ n * z ^ n) ≤ x * y * z := by
    calc rad (x ^ n * y ^ n * z ^ n)
        ≤ rad (x ^ n * y ^ n) * rad (z ^ n) := rad_mul_le (mul_pos hpos_x hpos_y) hpos_z
      _ ≤ (rad (x ^ n) * rad (y ^ n)) * rad (z ^ n) :=
          Nat.mul_le_mul_right _ (rad_mul_le hpos_x hpos_y)
      _ ≤ (x * y) * z :=
          Nat.mul_le_mul (Nat.mul_le_mul (rad_pow_le hx hn) (rad_pow_le hy hn)) (rad_pow_le hz hn)
  have hx_le : x ≤ z := by
    have : x ^ n ≤ z ^ n := by omega
    exact le_of_pow_le_pow_left₀ hn.ne' (Nat.zero_le z) this
  have hy_le : y ≤ z := by
    have : y ^ n ≤ z ^ n := by omega
    exact le_of_pow_le_pow_left₀ hn.ne' (Nat.zero_le z) this
  have hz2 : 2 ≤ z := by
    have h2zn : 2 ≤ z ^ n := by omega
    by_contra hlt
    have hz1 : z = 1 := by omega
    subst hz1; norm_num at h2zn
  have hzn : z ^ n ≤ K * z ^ 6 := by
    calc z ^ n
        ≤ K * rad (x ^ n * y ^ n * z ^ n) ^ 2 := habc
      _ ≤ K * (x * y * z) ^ 2 := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hrad 2)
      _ ≤ K * (z * z * z) ^ 2 :=
          Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.mul_le_mul_right z (Nat.mul_le_mul hx_le hy_le)) 2)
      _ = K * z ^ 6 := by ring
  by_contra hge
  push Not at hge
  have hpow : z ^ (n - 6) * z ^ 6 = z ^ n := by rw [← pow_add]; congr 1; omega
  have hle : z ^ (n - 6) ≤ K := by
    rw [← hpow] at hzn
    exact Nat.le_of_mul_le_mul_right hzn (pow_pos hz 6)
  have h2le : 2 ^ K ≤ z ^ (n - 6) := by
    calc 2 ^ K ≤ 2 ^ (n - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ z ^ (n - 6) := Nat.pow_le_pow_left hz2 (n - 6)
  have hlt := Nat.lt_two_pow_self (n := K)
  omega
