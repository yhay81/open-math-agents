import OMAStatements.S_mo_331989
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Rat.Defs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331989.main) := by
  intro h
  have hloc : IsLocalization (⊥ : Ideal ℤ).primeCompl ℚ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      have hx0 : x ≠ 0 := by simpa [Ideal.primeCompl] using hx
      exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hx0)
    · intro q
      refine ⟨(q.num, ⟨(q.den : ℤ), ?_⟩), ?_⟩
      · simp [Ideal.primeCompl, q.den_nz]
      · simp [Rat.mul_den_eq_num]
    · intro x y hxy
      refine ⟨⟨1, by simp [Ideal.primeCompl]⟩, ?_⟩
      have : x = y := Int.cast_injective hxy
      simp [this]
  have hlc := h ℤ ℚ (⊥ : Ideal ℤ)
  rcases hlc with ⟨U, Z, hU, hZ, hUZ⟩
  let botPt : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  have hbot_mem : botPt ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ ℚ)) := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    ext x
    simp [botPt, PrimeSpectrum.comap, Ideal.mem_comap]
  have hbot_U : botPt ∈ U := (hUZ ▸ hbot_mem).1
  have hbot_Z : botPt ∈ Z := (hUZ ▸ hbot_mem).2
  have hZ_univ : Z = Set.univ := by
    rw [PrimeSpectrum.isClosed_iff_zeroLocus_ideal] at hZ
    rcases hZ with ⟨I, rfl⟩
    ext q
    simp only [Set.mem_univ, iff_true, PrimeSpectrum.mem_zeroLocus]
    have hI : ∀ y ∈ I, y = 0 := by simpa [botPt, PrimeSpectrum.mem_zeroLocus] using hbot_Z
    intro y hy
    rw [hI y hy]
    exact q.asIdeal.zero_mem
  have hU_eq : U = Set.range (PrimeSpectrum.comap (algebraMap ℤ ℚ)) := by
    rw [hUZ, hZ_univ, Set.inter_univ]
  have hbasis := PrimeSpectrum.isTopologicalBasis_basic_opens (R := ℤ)
  rcases hbasis.isOpen_iff.mp hU botPt hbot_U with ⟨V, ⟨f, rfl⟩, hbot_V, hVU⟩
  have hf0 : f ≠ 0 := by
    simpa [botPt, PrimeSpectrum.mem_basicOpen] using hbot_V
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (f.natAbs + 1)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  have hp_ideal : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp_prime.ne_zero)).mpr hp_int
  let pPt : PrimeSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, hp_ideal⟩
  have hp_in_V : pPt ∈ PrimeSpectrum.basicOpen f := by
    rw [PrimeSpectrum.mem_basicOpen]
    intro hf_mem
    rw [Ideal.mem_span_singleton] at hf_mem
    have hdvd : p ∣ f.natAbs := Int.natCast_dvd.mp hf_mem
    have hpos : 0 < f.natAbs := Int.natAbs_pos.mpr hf0
    have hle : p ≤ f.natAbs := Nat.le_of_dvd hpos hdvd
    omega
  have hp_in_range : pPt ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ ℚ)) :=
    hU_eq ▸ hVU hp_in_V
  rcases hp_in_range with ⟨q, hq⟩
  have hq_bot : q.asIdeal = ⊥ := Ideal.eq_bot_of_prime q.asIdeal
  have hp_bot : (Ideal.span {(p : ℤ)} : Ideal ℤ) = ⊥ := by
    have h1 := congr_arg PrimeSpectrum.asIdeal hq
    simp only [pPt, PrimeSpectrum.comap, hq_bot] at h1
    ext x
    rw [← h1]
    simp [Ideal.mem_comap]
  have hp_zero : (p : ℤ) = 0 := by
    have hmem : (p : ℤ) ∈ (⊥ : Ideal ℤ) := hp_bot ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using hmem
  exact hp_prime.ne_zero (Int.natCast_eq_zero.mp hp_zero)
