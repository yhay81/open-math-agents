import OMAStatements.S_mo_380681
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380681.main := by
  intro d k hd hk
  have hneg1 : ∀ a b : ℕ, Even (a + b) → (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
    intro a b hab
    have hpow : (-1 : ℤ) ^ (a + b) = 1 := hab.neg_one_pow
    rw [pow_add] at hpow
    rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb <;>
      simp_all [Even.neg_one_pow, Odd.neg_one_pow]
  have hneg1_odd : ∀ a b : ℕ, Odd (a + b) → (-1 : ℤ) ^ a = -((-1 : ℤ) ^ b) := by
    intro a b hab
    have hpow : (-1 : ℤ) ^ (a + b) = -1 := hab.neg_one_pow
    rw [pow_add] at hpow
    rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb <;>
      simp_all [Even.neg_one_pow, Odd.neg_one_pow]
  have hdelta : OMA.S_mo_380681.surgeryDelta d k = (-1 : ℤ) ^ (d - k - 1) - (-1 : ℤ) ^ k := by
    unfold OMA.S_mo_380681.surgeryDelta OMA.S_mo_380681.chiSphere
    ring
  refine ⟨by omega, by omega, by omega, hdelta, ?_, ?_, ?_, ?_, ?_⟩
  · intro hodd
    rw [hdelta]
    rcases hodd with ⟨t, ht⟩
    have hev : Even ((d - k - 1) + k) := ⟨t, by omega⟩
    rw [hneg1 _ _ hev, sub_self]
  · intro hev
    rw [hdelta]
    rcases hev with ⟨t, ht⟩
    have hodd : Odd ((d - k - 1) + k) := ⟨t - 1, by omega⟩
    rw [hneg1_odd _ _ hodd]
    ring
  · intro hev
    unfold OMA.S_mo_380681.chiSphere
    rcases hev with ⟨t, ht⟩
    have hodd : Odd ((d - k - 1) + k) := ⟨t - 1, by omega⟩
    rw [hneg1_odd _ _ hodd]
    rcases Nat.even_or_odd k with hk1 | hk1 <;> simp [hk1.neg_one_pow]
  · decide
  · intro m hm
    unfold OMA.S_mo_380681.surgeryDelta OMA.S_mo_380681.chiSphere
    have hodd : Odd (2 * m - 0 - 1) := ⟨m - 1, by omega⟩
    rw [hodd.neg_one_pow]
    norm_num
