import OMAStatements.S_mo_180563

theorem OMA.solution : type_of% @OMA.S_mo_180563.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e01 e02 e03 e12 e13 e23
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      ext i
      fin_cases i <;> simp [OMA.S_mo_180563.plane] <;> linarith
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      have h4 := congrFun h 4
      have h5 := congrFun h 5
      simp [OMA.S_mo_180563.plane] at h0 h1 h2 h3 h4 h5
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro a b
    let d : ℕ := a.den * b.den
    have hd_pos : 0 < d := Nat.mul_pos a.pos b.pos
    refine ⟨(1 : ℝ) / (d : ℝ), by positivity, a.num * b.den, b.num * a.den, ?_⟩
    have ha : (a : ℝ) = (a.num * b.den : ℝ) / (d : ℝ) := by
      rw [Rat.cast_def]
      have h1 : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
      have h2 : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.pos.ne'
      simp [d]; field_simp
    have hb : (b : ℝ) = (b.num * a.den : ℝ) / (d : ℝ) := by
      rw [Rat.cast_def]
      have h1 : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
      have h2 : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.pos.ne'
      simp [d]; field_simp
    ext i
    fin_cases i <;> simp [OMA.S_mo_180563.plane, ha, hb] <;> ring
  · intro a b ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - ε / 2 < a + ε / 2 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show b - ε / 2 < b + ε / 2 by linarith)
    refine ⟨q, r, fun i => ?_⟩
    have hqa : |a - (q : ℝ)| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hrb : |b - (r : ℝ)| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    fin_cases i <;> simp [OMA.S_mo_180563.plane]
    · linarith
    · linarith
    · rw [abs_lt]; constructor <;> linarith [abs_lt.mp hqa, abs_lt.mp hrb]
    · rw [abs_lt]; constructor <;> linarith [abs_lt.mp hqa, abs_lt.mp hrb]
    · linarith
    · linarith
  · intro a b ha hirr t w heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp [OMA.S_mo_180563.plane] at h0 h1
    have ht : t ≠ 0 := by intro h; rw [h, zero_mul] at h0; exact ha h0
    have hw0 : (w 0 : ℝ) ≠ 0 := by intro h; rw [h, mul_zero] at h0; exact ha h0
    have hrat : b / a = ((w 1 / w 0 : ℚ) : ℝ) := by
      rw [h0, h1, Rat.cast_div]
      field_simp
    exact hirr ⟨w 1 / w 0, hrat.symm⟩
  · simpa using irrational_sqrt_two
