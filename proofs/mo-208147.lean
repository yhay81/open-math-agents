import OMAStatements.S_mo_208147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  constructor
  · rintro ⟨x, y, hxy⟩
    have hd : (a.gcd b : ℤ) ∣ (n : ℤ) := by
      rw [← hxy]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) x)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) y)
    exact Int.natCast_dvd_natCast.mp hd
  · intro hd
    have hd' : (a.gcd b : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hd
    rcases hd' with ⟨k, hk⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    have hbez : (a.gcd b : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b :=
      Int.gcd_eq_gcd_ab a b
    calc a * (Int.gcdA a b * k) + b * (Int.gcdB a b * k)
        = (a * Int.gcdA a b + b * Int.gcdB a b) * k := by ring
      _ = (a.gcd b : ℤ) * k := by rw [← hbez]
      _ = (n : ℤ) := hk.symm
