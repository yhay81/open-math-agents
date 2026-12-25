import OMAStatements.S_mo_152360
import Mathlib

open OMA.S_mo_152360

theorem OMA.solution : type_of% @OMA.S_mo_152360.main := by
  refine ⟨?_, ?_, ?_⟩
  -- (1)
  · intro R _ _ _ K _ _ _
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
    have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    have hϖK_ne : algebraMap R K ϖ ≠ 0 := by
      intro h0; exact hϖ_ne (hinj (h0.trans (map_zero _).symm))
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨Units.mk0 (algebraMap R K ϖ) hϖK_ne, fun v hv => ?_⟩
      have hrv : (v : R) = ϖ := hinj hv
      exact hϖ.not_isUnit (hrv ▸ v.isUnit)
    · refine ⟨(algebraMap R K ϖ)⁻¹, fun r hr => ?_⟩
      have h1 : algebraMap R K (r * ϖ) = algebraMap R K 1 := by
        rw [map_mul, hr, inv_mul_cancel₀ hϖK_ne, map_one]
      have hmul : r * ϖ = 1 := hinj h1
      exact hϖ.not_isUnit ⟨⟨ϖ, r, by rw [mul_comm]; exact hmul, hmul⟩, rfl⟩
    · intro n hn z hz
      have hint : IsIntegral R z := by
        refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hn), ?_⟩
        simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hz]
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      have hrn : r ^ n = 1 := hinj (by rw [map_pow, hr, hz, map_one])
      refine ⟨r, ⟨hrn, hr⟩, fun r' ⟨_, hr'⟩ => hinj (hr'.trans hr.symm)⟩
  -- (2)
  · intro V _ n hsym
    refine ⟨?_, ?_⟩
    · intro c
      have hsum : ∑ i : V, twist n c i = -(∑ i : V, twist n c i) := by
        simp only [twist]
        calc ∑ i : V, ∑ j : V, (n i j : ℤ) * (c j - c i)
            = ∑ j : V, ∑ i : V, (n i j : ℤ) * (c j - c i) := Finset.sum_comm
          _ = ∑ i : V, ∑ j : V, (n j i : ℤ) * (c i - c j) := rfl
          _ = ∑ i : V, ∑ j : V, -((n i j : ℤ) * (c j - c i)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hsym j i]; ring
          _ = ∑ i : V, -(∑ j : V, (n i j : ℤ) * (c j - c i)) := by
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_neg_distrib]
          _ = -(∑ i : V, ∑ j : V, (n i j : ℤ) * (c j - c i)) := by
              rw [Finset.sum_neg_distrib]
      omega
    · rintro ⟨i0, j0, hne, hpos⟩
      classical
      let f : ℤ → (V → ℤ) := fun m => twist n (fun k => if k = j0 then m else 0)
      have hfi0 : ∀ m : ℤ, f m i0 = (n i0 j0 : ℤ) * m := by
        intro m
        simp only [f, twist, if_neg hne, sub_zero]
        rw [Finset.sum_eq_single j0]
        · simp
        · intro j _ hj; simp [hj]
        · intro hnot; exact (hnot (Finset.mem_univ j0)).elim
      have hinj : Function.Injective f := by
        intro m1 m2 h
        have h1 : (n i0 j0 : ℤ) * m1 = (n i0 j0 : ℤ) * m2 := by
          rw [← hfi0 m1, ← hfi0 m2, h]
        have hposZ : (n i0 j0 : ℤ) ≠ 0 := by omega
        exact mul_left_cancel₀ hposZ h1
      exact Set.infinite_of_injective_forall_mem hinj (fun m => Set.mem_range_self _)
  -- (3)
  · intro k hk d a
    have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
    have htw_true : ∀ c : Bool → ℤ, twist (twoComp k) c true = (k : ℤ) * (c false - c true) := by
      intro c; simp [twist, twoComp]
    have htw_false : ∀ c : Bool → ℤ, twist (twoComp k) c false = -((k : ℤ) * (c false - c true)) := by
      intro c; simp [twist, twoComp]; ring
    let q : ℤ := -((d true - a) / (k : ℤ))
    let e0 : Bool → ℤ := fun i => d i + twist (twoComp k) (fun b => if b then 0 else q) i
    have he0_true : e0 true = d true + (k : ℤ) * q := by
      simp [e0, htw_true]
    have hmod_lo : 0 ≤ (d true - a) % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hkZ)
    have hmod_hi : (d true - a) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ hkZ
    have hdiv : (k : ℤ) * ((d true - a) / (k : ℤ)) + (d true - a) % (k : ℤ) = d true - a :=
      Int.mul_ediv_add_emod (d true - a) (k : ℤ)
    have he0_eq : e0 true = a + (d true - a) % (k : ℤ) := by
      rw [he0_true]; dsimp only [q]; linarith
    refine ⟨e0, ⟨⟨fun b => if b then 0 else q, rfl⟩, by omega, by omega⟩, ?_⟩
    rintro e ⟨⟨c, rfl⟩, hlo, hhi⟩
    have hm_eq : c false - c true = q := by
      have h1 : a ≤ d true + (k : ℤ) * (c false - c true) := by simpa [htw_true] using hlo
      have h2 : d true + (k : ℤ) * (c false - c true) < a + (k : ℤ) := by simpa [htw_true] using hhi
      have h3 : (k : ℤ) * (c false - c true - q) < (k : ℤ) := by linarith
      have h4 : -((k : ℤ)) < (k : ℤ) * (c false - c true - q) := by linarith
      have h5 : c false - c true - q = 0 := by nlinarith
      linarith
    funext b
    cases b
    · simp [e0, htw_false, hm_eq]
    · simp [e0, htw_true, hm_eq]
