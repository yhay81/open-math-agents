import OMAStatements.S_mo_275343
import Mathlib

open OMA.S_mo_275343 in
theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A hcol
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := A.map φ
  have hsum : ∀ j : Fin n, ∑ i : Fin n, B i j = 0 := by
    intro j
    rcases hcol j with ⟨k, hk⟩
    change ∑ i : Fin n, φ (A i j) = 0
    rw [← map_sum, hk]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [map_add]
    change (k : ZMod 2) + (k : ZMod 2) = 0
    rw [show (k : ZMod 2) + (k : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) by ring, h2, zero_mul]
  let v : Fin n → ZMod 2 := fun _ => 1
  have hv : v ≠ 0 := by
    intro hv0
    have := congr_fun hv0 ⟨0, hn⟩
    simp [v] at this
  have hmul : B.transpose.mulVec v = 0 := by
    ext j
    simp [Matrix.mulVec, dotProduct, v, hsum j]
  have hdetT : B.transpose.det = 0 := by
    by_contra hne
    have hunit : IsUnit B.transpose.det := isUnit_iff_ne_zero.mpr hne
    have hzero : v = 0 := by
      have := congr_arg (B.transpose⁻¹.mulVec) hmul
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B.transpose hunit] using this
    exact hv hzero
  have hBdet : B.det = 0 := by simpa [Matrix.det_transpose] using hdetT
  have hmod : (A.det : ZMod 2) = 0 := by
    have : φ A.det = B.det := φ.map_det A
    simpa [φ, hBdet] using this
  constructor
  · intro h1; rw [h1] at hmod; norm_num at hmod
  · intro hm1; rw [hm1] at hmod; norm_num at hmod
