import OMAStatements.S_mo_484191
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Prod

theorem OMA.solution : type_of% @OMA.S_mo_484191.main := by
  have hclass : ∀ f : (ℂ × ℂ) →ₗ[ℂ] ℂ, OMA.S_mo_484191.Mult f →
      (∀ x, f x = 0) ∨ (∀ x, f x = x.1) ∨ (∀ x, f x = x.2) := by
    intro f hf
    set a : ℂ := f (1, 0)
    set b : ℂ := f (0, 1)
    have hfx : ∀ x : ℂ × ℂ, f x = x.1 * a + x.2 * b := by
      intro x
      have hx : x = x.1 • ((1, 0) : ℂ × ℂ) + x.2 • ((0, 1) : ℂ × ℂ) := by
        ext <;> simp
      calc
        f x = f (x.1 • (1, 0) + x.2 • (0, 1)) := by rw [← hx]
        _ = x.1 * a + x.2 * b := by
          simp only [map_add, map_smul, smul_eq_mul, a, b]
    have ha2 : a * a = a := by
      have h := hf (1, 0) (1, 0)
      simpa [a] using h.symm
    have hb2 : b * b = b := by
      have h := hf (0, 1) (0, 1)
      simpa [b] using h.symm
    have hab : a * b = 0 := by
      have h := hf (1, 0) (0, 1)
      have hmul : ((1, 0) : ℂ × ℂ) * (0, 1) = 0 := by ext <;> simp
      rw [hmul, map_zero] at h
      exact h.symm
    have ha : a = 0 ∨ a = 1 := by
      have h : a * (a - 1) = 0 := by
        rw [mul_sub, mul_one, ha2, sub_self]
      rcases mul_eq_zero.mp h with h0 | h1
      · left; exact h0
      · right; exact sub_eq_zero.mp h1
    have hb : b = 0 ∨ b = 1 := by
      have h : b * (b - 1) = 0 := by
        rw [mul_sub, mul_one, hb2, sub_self]
      rcases mul_eq_zero.mp h with h0 | h1
      · left; exact h0
      · right; exact sub_eq_zero.mp h1
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
    · left; intro x; simp [hfx, ha0, hb0]
    · right; right; intro x; simp [hfx, ha0, hb1]
    · right; left; intro x; simp [hfx, ha1, hb0]
    · rw [ha1, hb1, mul_one] at hab; exact absurd hab one_ne_zero
  refine ⟨hclass, ?_⟩
  rintro ⟨s, t, r, p, q, hr, hp, hq, hrs, hrt, hps, hpt, hqs, hqt⟩
  have h10 : (1 : ℂ) ≠ 0 := one_ne_zero
  rcases hclass r hr with h0 | h1 | h2
  · have := hrs 1; rw [h0] at this; exact h10 this.symm
  · have hs1 : (s 1).1 = 1 := by simpa [h1] using hrs 1
    have ht1 : (t 1).1 = 1 := by simpa [h1] using hrt 1
    rcases hclass p hp with hp0 | hp1 | hp2
    · have := hps 1; rw [hp0] at this; exact h10 this.symm
    · have := hpt 1; rw [hp1, ht1] at this; exact h10 this
    · have ht2 : (t 1).2 = 0 := by simpa [hp2] using hpt 1
      rcases hclass q hq with hq0 | hq1 | hq2
      · have := hqt 1; rw [hq0] at this; exact h10 this.symm
      · have := hqs 1; rw [hq1, hs1] at this; exact h10 this
      · have := hqt 1; rw [hq2, ht2] at this; exact h10 this.symm
  · have hs2 : (s 1).2 = 1 := by simpa [h2] using hrs 1
    have ht2 : (t 1).2 = 1 := by simpa [h2] using hrt 1
    rcases hclass p hp with hp0 | hp1 | hp2
    · have := hps 1; rw [hp0] at this; exact h10 this.symm
    · have ht1 : (t 1).1 = 0 := by simpa [hp1] using hpt 1
      rcases hclass q hq with hq0 | hq1 | hq2
      · have := hqt 1; rw [hq0] at this; exact h10 this.symm
      · have := hqt 1; rw [hq1, ht1] at this; exact h10 this.symm
      · have := hqs 1; rw [hq2, hs2] at this; exact h10 this
    · have := hpt 1; rw [hp2, ht2] at this; exact h10 this
