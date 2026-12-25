import OMAStatements.S_mo_368165
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368165.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ H H' _ _ _ _ pull push d hd hcomp
    rcases hd with ⟨u, hu⟩
    let r : H' →ₗ[R] H := ((↑u⁻¹ : R) • push)
    have hleft : r.comp pull = LinearMap.id := by
      ext x
      have hx : push (pull x) = (d : R) • x := by
        simpa using LinearMap.congr_fun hcomp x
      change (↑u⁻¹ : R) • push (pull x) = x
      rw [hx, ← hu, smul_smul, Units.inv_mul, one_smul]
    have hinj : Function.Injective pull := by
      intro x y hxy
      have := congrArg r hxy
      simpa using (LinearMap.congr_fun hleft x).symm.trans (this.trans (LinearMap.congr_fun hleft y))
    have hcompl : IsCompl (LinearMap.range pull) (LinearMap.ker r) := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        rintro _ ⟨x, rfl⟩ hx
        have hrx : r (pull x) = 0 := hx
        have hx0 : x = 0 := by
          have := LinearMap.congr_fun hleft x
          simpa [hrx] using this.symm
        simp [hx0]
      · rw [codisjoint_iff, eq_top_iff]
        intro y _
        have hy : y = pull (r y) + (y - pull (r y)) := (add_sub_cancel _ _).symm
        rw [hy]
        refine Submodule.add_mem_sup ⟨r y, rfl⟩ ?_
        change r (y - pull (r y)) = 0
        rw [map_sub]
        have hrr : r (pull (r y)) = r y := by
          simpa using LinearMap.congr_fun hleft (r y)
        rw [hrr, sub_self]
    exact ⟨r, hleft, hinj, hcompl⟩
  · intro p d hp hpd
    refine ⟨0, 0, ?_, ?_⟩
    · ext
      have hd0 : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
      simp [hd0]
    · intro hinj
      have h01 : (0 : ZMod p) = 1 := hinj (by subsingleton)
      exact zero_ne_one h01
  · intro H _ H' _ d pull push hcop hcomp
    have hspan_top : Ideal.span (Set.range fun ℓ => (d ℓ : ℤ)) = ⊤ := by
      by_contra hne
      rcases Ideal.exists_le_maximal _ hne with ⟨M, hMmax, hle⟩
      have hMprime : M.IsPrime := hMmax.isPrime
      have hMq : M = Ideal.span {Submodule.IsPrincipal.generator M} :=
        (Submodule.IsPrincipal.span_singleton_generator M).symm
      set q : ℤ := Submodule.IsPrincipal.generator M
      have hq0 : q ≠ 0 := by
        intro hz
        have hbot : M = ⊥ := by rw [hMq, hz, Ideal.span_singleton_zero]
        have h2mem : (d ⟨2, Nat.prime_two⟩ : ℤ) ∈ M := hle (Ideal.subset_span ⟨⟨2, Nat.prime_two⟩, rfl⟩)
        rw [hbot, Ideal.mem_bot] at h2mem
        have hd2 : d ⟨2, Nat.prime_two⟩ = 0 := by omega
        have hcop2 := hcop ⟨2, Nat.prime_two⟩
        rw [hd2, Nat.coprime_zero_left] at hcop2
        exact absurd hcop2 (by decide)
      have hqprime : Prime q := (Ideal.span_singleton_prime hq0).mp (hMq ▸ hMprime)
      have hqnat : q.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hqprime
      let ℓ : {ℓ : ℕ // ℓ.Prime} := ⟨q.natAbs, hqnat⟩
      have hdmem : (d ℓ : ℤ) ∈ M := hle (Ideal.subset_span ⟨ℓ, rfl⟩)
      rw [hMq, Ideal.mem_span_singleton] at hdmem
      have hdvd : q.natAbs ∣ d ℓ := by
        have := Int.natAbs_dvd_natAbs.mpr hdmem
        simpa using this
      have hunit := hcop ℓ
      have hle1 : q.natAbs ∣ 1 := by
        have h := Nat.dvd_gcd hdvd dvd_rfl
        have hg : (d ℓ).gcd q.natAbs = 1 := hunit.gcd_eq_one
        rwa [hg] at h
      exact hqnat.not_dvd_one hle1
    have hmem : (1 : ℤ) ∈ Ideal.span (Set.range fun ℓ => (d ℓ : ℤ)) :=
      hspan_top ▸ Submodule.mem_top
    change (1 : ℤ) ∈ Submodule.span ℤ (Set.range fun ℓ => (d ℓ : ℤ)) at hmem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨c, hc⟩
    have hlin : ∀ x : H, ∑ ℓ ∈ c.support, c ℓ • push ℓ (pull ℓ x) = x := by
      intro x
      have hsum : ∑ ℓ ∈ c.support, c ℓ * (d ℓ : ℤ) = 1 := by
        simpa [Finsupp.sum, smul_eq_mul] using hc
      calc
        ∑ ℓ ∈ c.support, c ℓ • push ℓ (pull ℓ x)
            = ∑ ℓ ∈ c.support, c ℓ • ((d ℓ : ℤ) • x) := by
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              have hx : push ℓ (pull ℓ x) = (d ℓ : ℤ) • x := by
                simpa using DFunLike.congr_fun (hcomp ℓ) x
              rw [hx]
        _ = ∑ ℓ ∈ c.support, (c ℓ * (d ℓ : ℤ)) • x := by
              refine Finset.sum_congr rfl fun ℓ _ => (mul_smul (c ℓ) (d ℓ : ℤ) x).symm
        _ = (∑ ℓ ∈ c.support, c ℓ * (d ℓ : ℤ)) • x := by
              rw [Finset.sum_smul]
        _ = x := by rw [hsum, one_smul]
    refine ⟨?_, c.support, fun ℓ => c ℓ, hlin⟩
    intro x hx
    rw [← hlin x]
    exact Finset.sum_eq_zero fun ℓ _ => by simp [hx ℓ]
