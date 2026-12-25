import OMAStatements.S_mo_496439
import Mathlib

open NumberField

theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hdeg p hp q hq hlo hgt hdvd
  have hple : p ≤ q.ramificationIdx ℤ := Nat.le_of_dvd (by omega) hdvd
  set pI : Ideal ℤ := Ideal.span {(p : ℤ)} with hpI_def
  have hpI_prime : pI.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
      (Int.prime_iff_natAbs_prime.2 (by simpa using hp))
  have hpI_max : pI.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    ((Int.prime_iff_natAbs_prime.2 (by simpa using hp)).irreducible)
  have hpI_ne : pI ≠ ⊥ := by
    simp [hpI_def, hp.ne_zero]
  have hsum : ∑ P : pI.primesOver (𝓞 K), P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ =
      Module.finrank ℤ (𝓞 K) :=
    Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K) (p := pI)
  have hrank : Module.finrank ℤ (𝓞 K) = 4 := by
    rw [RingOfIntegers.rank K, hdeg]
  have hqmem : (⟨q, hq, hlo⟩ : pI.primesOver (𝓞 K)) ∈
      (Finset.univ : Finset (pI.primesOver (𝓞 K))) := Finset.mem_univ _
  have hterm_le : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤ 4 := by
    rw [← hrank, ← hsum]
    exact Finset.single_le_sum
      (f := fun P : pI.primesOver (𝓞 K) => P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) hqmem
  have hf_pos : 1 ≤ q.inertiaDeg ℤ := by
    have hq_max : q.IsMaximal := hq.isMaximal (by
      intro hbot
      apply hpI_ne
      have h1 := hlo.1
      rw [hbot] at h1
      rw [h1]
      ext x
      simp [Ideal.under_def, Int.cast_eq_zero])
    have hne : q.inertiaDeg ℤ ≠ 0 := by
      have : q.inertiaDeg ℤ = pI.inertiaDeg' q := (Ideal.inertiaDeg'_eq_inertiaDeg pI q).symm
      rw [this]
      exact Ideal.inertiaDeg'_ne_zero pI q
    omega
  have he_le : q.ramificationIdx ℤ ≤ 4 := by
    calc q.ramificationIdx ℤ = q.ramificationIdx ℤ * 1 := (mul_one _).symm
      _ ≤ q.ramificationIdx ℤ * q.inertiaDeg ℤ := Nat.mul_le_mul_left _ hf_pos
      _ ≤ 4 := hterm_le
  have hp_le4 : p ≤ 4 := hple.trans he_le
  have hp_ge2 : 2 ≤ p := hp.two_le
  interval_cases p
  · left; rfl
  · right; rfl
  · exact absurd hp (by decide)
