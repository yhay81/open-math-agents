import OMAStatements.S_mo_427352
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427352.main := by
  intro p q a b hgcd
  have hcop : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: surgH1 p q a b ≃+ ℤ ⧸ zmultiples (p*b - q*a)
    obtain ⟨s, r', hsr⟩ := hcop
    -- s * p + r' * q = 1, set r = -r' so p * s - q * r = 1
    set r : ℤ := -r'
    have hdet : p * s - q * r = 1 := by linear_combination hsr
    let u : ℤ := s * a - r * b
    let v : ℤ := p * b - q * a
    let N : AddSubgroup (ℤ × ℤ) := AddSubgroup.closure ({(p, q), (a, b)} : Set (ℤ × ℤ))
    let φ : ℤ × ℤ →+ ℤ ⧸ AddSubgroup.zmultiples v :=
      { toFun := fun xy => QuotientAddGroup.mk (p * xy.2 - q * xy.1)
        map_zero' := by simp
        map_add' := fun x y => by
          change QuotientAddGroup.mk (p * (x.2 + y.2) - q * (x.1 + y.1)) =
            QuotientAddGroup.mk ((p * x.2 - q * x.1) + (p * y.2 - q * y.1))
          congr 1; ring }
    have hsurj : Function.Surjective φ := by
      intro z
      refine QuotientAddGroup.induction_on z fun t => ⟨(r * t, s * t), ?_⟩
      change QuotientAddGroup.mk (p * (s * t) - q * (r * t)) = QuotientAddGroup.mk t
      congr 1
      linear_combination t * hdet
    have hker : φ.ker = N := by
      ext ⟨x, y⟩
      rw [AddMonoidHom.mem_ker]
      have hmem_iff : φ (x, y) = 0 ↔ ∃ k : ℤ, k * v = p * y - q * x := by
        change (QuotientAddGroup.mk (p * y - q * x) : ℤ ⧸ AddSubgroup.zmultiples v) = 0 ↔ _
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
        simp [zsmul_eq_mul]
      rw [hmem_iff]
      constructor
      · rintro ⟨k, hk⟩
        have hxy : (x, y) = (s * x - r * y - k * u) • (p, q) + k • (a, b) := by
          ext
          · change x = (s * x - r * y - k * u) * p + k * a
            linear_combination (k * a - x) * hdet - r * hk
          · change y = (s * x - r * y - k * u) * q + k * b
            linear_combination (k * b - y) * hdet - s * hk
        rw [hxy]
        exact N.add_mem (N.zsmul_mem (AddSubgroup.subset_closure (by simp)) _)
          (N.zsmul_mem (AddSubgroup.subset_closure (by simp)) _)
      · intro hmem
        refine AddSubgroup.closure_induction
          (p := fun xy _ => ∃ k : ℤ, k * v = p * xy.2 - q * xy.1) ?_ ?_ ?_ ?_ hmem
        · rintro _ (rfl | rfl)
          · exact ⟨0, by dsimp; ring⟩
          · exact ⟨1, by dsimp [v]; ring⟩
        · exact ⟨0, by simp⟩
        · rintro _ _ _ _ ⟨k1, hk1⟩ ⟨k2, hk2⟩
          exact ⟨k1 + k2, by dsimp at hk1 hk2 ⊢; linear_combination hk1 + hk2⟩
        · rintro _ _ ⟨k, hk⟩
          exact ⟨-k, by dsimp at hk ⊢; linear_combination -hk⟩
    exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩
  · -- Part 2: p ∣ (p*b - q*a) ↔ p ∣ a
    change p ∣ p * b - q * a ↔ p ∣ a
    constructor
    · intro h
      have hqa : p ∣ q * a := by
        have h1 : p ∣ p * b - (p * b - q * a) := dvd_sub (dvd_mul_right p b) h
        simpa using h1
      exact hcop.dvd_of_dvd_mul_left hqa
    · intro ha
      exact dvd_sub (dvd_mul_right p b) (dvd_mul_of_dvd_right ha q)
  · -- Part 3: a = p*k, gcd(a,b)=1 → gcd(k,b)=1 ∧ slopeDet = p*(b - q*k)
    intro k hk hgab
    refine ⟨?_, ?_⟩
    · have hc : IsCoprime (p * k) b := Int.isCoprime_iff_gcd_eq_one.mpr (hk ▸ hgab)
      obtain ⟨x, y, hxy⟩ := hc
      exact Int.isCoprime_iff_gcd_eq_one.mp ⟨x * p, y, by linear_combination hxy⟩
    · change p * b - q * a = p * (b - q * k)
      rw [hk]; ring
  · -- Part 4: slopeDet = 1 classification
    intro a' b' h1 h2
    change p * b - q * a = 1 at h1
    change p * b' - q * a' = 1 at h2
    have hlin : p * (b' - b) = q * (a' - a) := by linear_combination h2 - h1
    have hpdvd : p ∣ a' - a := hcop.dvd_of_dvd_mul_left ⟨b' - b, hlin.symm⟩
    obtain ⟨t, ht⟩ := hpdvd
    by_cases hp : p = 0
    · subst hp
      simp only [zero_mul, zero_sub] at h1 h2
      have hqa : q * (a' - a) = 0 := by linear_combination h1 - h2
      have hqne : q ≠ 0 := by intro hq0; simp [hq0] at h1
      have haa' : a' = a := sub_eq_zero.mp ((mul_eq_zero.mp hqa).resolve_left hqne)
      have hqsq : q * q = 1 := by
        rw [Int.gcd_zero_left] at hgcd
        rcases Int.natAbs_eq_iff.mp (show q.natAbs = 1 from by exact_mod_cast hgcd) with hq1 | hq1
        · simp [hq1]
        · simp [hq1]
      refine ⟨q * (b' - b), by simp [haa'], ?_⟩
      linear_combination -(b' - b) * hqsq
    · refine ⟨t, by linear_combination ht, ?_⟩
      have : p * (b' - b) = p * (t * q) := by rw [hlin, ht]; ring
      have hbb' : b' - b = t * q := mul_left_cancel₀ hp this
      linear_combination hbb'
