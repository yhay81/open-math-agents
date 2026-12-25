import OMAStatements.S_mo_48669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  by_contra hne
  push Not at hne
  obtain ⟨hp2, hq2⟩ := hne
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have hmod : (2 : ℤ) ∣ f.eval (p : ℤ) - f.eval 1 := by
    have hd : ((p : ℤ) - 1) ∣ f.eval (p : ℤ) - f.eval 1 := Polynomial.sub_dvd_eval_sub (p : ℤ) 1 f
    have hp1 : (2 : ℤ) ∣ (p : ℤ) - 1 := by
      rcases hp_odd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    exact dvd_trans hp1 hd
  have hq_even : (2 : ℤ) ∣ (q : ℤ) := by
    rw [← h]
    simpa using dvd_add hmod he
  have hq_ev_nat : 2 ∣ q := Int.natCast_dvd_natCast.mp hq_even
  rcases hq_odd with ⟨k, hk⟩
  omega
