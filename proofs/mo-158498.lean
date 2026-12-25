import OMAStatements.S_mo_158498
import Mathlib

open OMA.S_mo_158498

theorem OMA.solution : type_of% @OMA.S_mo_158498.main := by
  intro K _ _ Dx Dl x l y hDx hDl hLx hLl hy hxl hl h1l heq
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h4 : (4 : K) ≠ 0 := by norm_num
  have hd_one : ∀ D : Derivation ℤ K K, D 1 = 0 := fun D => D.map_one_eq_zero
  have hd_two : ∀ D : Derivation ℤ K K, D (2 : K) = 0 := fun D => by
    rw [show (2 : K) = 1 + 1 by norm_num, map_add, D.map_one_eq_zero, add_zero]
  have hd_inv : ∀ (D : Derivation ℤ K K) (a : K), a ≠ 0 → D a⁻¹ = -(D a) / a ^ 2 := by
    intro D a ha
    have h1 : D (a * a⁻¹) = 0 := by rw [mul_inv_cancel₀ ha, hd_one]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at h1
    rw [eq_div_iff (pow_ne_zero 2 ha)]
    have hmul : a * a * D a⁻¹ = -(D a) := by
      calc a * a * D a⁻¹ = a * (a * D a⁻¹) := by ring
        _ = a * (-(a⁻¹ * D a)) := by rw [eq_neg_of_add_eq_zero_left h1]
        _ = -((a * a⁻¹) * D a) := by ring
        _ = -(D a) := by rw [mul_inv_cancel₀ ha, one_mul]
    simpa [sq, mul_comm] using hmul
  have hd_div : ∀ (D : Derivation ℤ K K) (a b : K), b ≠ 0 →
      D (a / b) = (D a * b - a * D b) / b ^ 2 := by
    intro D a b hb
    rw [div_eq_mul_inv, D.leibniz, smul_eq_mul, smul_eq_mul, hd_inv D b hb]
    field_simp [hb]
    ring
  have hd_pow : ∀ (D : Derivation ℤ K K) (a : K) (n : ℕ), D (a ^ n) = (n : K) * a ^ (n - 1) * D a := by
    intro D a n
    induction n with
    | zero => simp [hd_one]
    | succ n ih =>
      rw [pow_succ, D.leibniz, smul_eq_mul, smul_eq_mul, ih]
      cases n with
      | zero => simp
      | succ m => push_cast; ring
  have hDy : Dx y = (3 * x ^ 2 - 2 * (1 + l) * x + l) / (2 * y) := by
    have h := congr_arg Dx heq
    rw [hd_pow Dx y 2] at h
    have hrhs : Dx (x * (x - 1) * (x - l)) = 3 * x ^ 2 - 2 * (1 + l) * x + l := by
      simp only [Derivation.leibniz, smul_eq_mul, map_sub, hd_one, hDx, hDl]
      ring
    rw [hrhs] at h
    field_simp [h2, hy]
    linear_combination h
  have hLy : Dl y = -x * (x - 1) / (2 * y) := by
    have h := congr_arg Dl heq
    rw [hd_pow Dl y 2] at h
    have hrhs : Dl (x * (x - 1) * (x - l)) = -x * (x - 1) := by
      simp only [Derivation.leibniz, smul_eq_mul, map_sub, hd_one, hLx, hLl]
      ring
    rw [hrhs] at h
    field_simp [h2, hy]
    linear_combination h
  have hLy_inv : Dl y⁻¹ = x * (x - 1) / (2 * y ^ 3) := by
    rw [hd_inv Dl y hy, hLy]
    field_simp [h2, hy]
  have hLLy_inv : Dl (Dl y⁻¹) = 3 * x ^ 2 * (x - 1) ^ 2 / (4 * y ^ 5) := by
    rw [hLy_inv, hd_div Dl _ _ (mul_ne_zero h2 (pow_ne_zero 3 hy))]
    have hnum : Dl (x * (x - 1)) = 0 := by
      simp only [Derivation.leibniz, smul_eq_mul, map_sub, hd_one, hLx]
      ring
    have hden : Dl (2 * y ^ 3) = 2 * (3 * y ^ 2 * Dl y) := by
      rw [Dl.leibniz, smul_eq_mul, smul_eq_mul, hd_two, mul_zero, add_zero, hd_pow Dl y 3]
      push_cast; ring
    rw [hnum, hden, hLy]
    field_simp [h2, h4, hy]
    ring
  have hD_xly : Dx (y / (x - l)) = (Dx y * (x - l) - y) / (x - l) ^ 2 := by
    rw [hd_div Dx y (x - l) hxl, map_sub, hDx, hDl, sub_zero, mul_one]
  have hy4 : y ^ 4 = (x * (x - 1) * (x - l)) ^ 2 := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = _ := by rw [heq]
  refine ⟨?_, ?_, ?_⟩
  -- (1) Picard-Fuchs
  · rw [hLLy_inv, hLy_inv]
    rw [show y / (2 * (x - l) ^ 2) = (y / (x - l) ^ 2) / 2 by field_simp [h2, hxl]]
    rw [hd_div Dx _ 2 h2, hd_two, mul_zero, sub_zero]
    rw [hd_div Dx y ((x - l) ^ 2) (pow_ne_zero 2 hxl), hd_pow Dx (x - l) 2,
        map_sub, hDx, hDl, sub_zero, hDy]
    field_simp [h2, h4, hy, hxl]
    rw [hy4, heq]
    ring
  -- (2) nabla omega
  · rw [hLy_inv, show y / (l * (1 - l) * (x - l)) = (y / (x - l)) / (l * (1 - l)) by field_simp [hl, h1l, hxl]]
    rw [hd_div Dx _ (l * (1 - l)) (mul_ne_zero hl h1l),
        show Dx (l * (1 - l)) = 0 by simp [Derivation.leibniz, map_sub, hd_one, hDl],
        mul_zero, sub_zero, hD_xly, hDy]
    field_simp [h2, hy, hxl, hl, h1l]
    rw [heq]
    ring
  -- (3) nabla eta
  · rw [Dl.leibniz, smul_eq_mul, smul_eq_mul, hLx, mul_zero, add_zero, hLy_inv]
    rw [show y / ((1 - l) * (x - l)) = (y / (x - l)) / (1 - l) by field_simp [h1l, hxl]]
    rw [hd_div Dx _ (1 - l) h1l,
        show Dx (1 - l) = 0 by simp [map_sub, hd_one, hDl],
        mul_zero, sub_zero, hD_xly, hDy]
    field_simp [h2, hy, hxl, h1l]
    rw [heq]
    ring
