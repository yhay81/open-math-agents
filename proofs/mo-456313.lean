import OMAStatements.S_mo_456313

open scoped Matrix

private def skew (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -z, y; z, 0, -x; -y, x, 0]

private lemma skew_transpose (x y z : ℝ) : (skew x y z)ᵀ = -(skew x y z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

private lemma eq_skew_of_skew {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : Xᵀ = -X) :
    X = skew (X 2 1) (X 0 2) (X 1 0) := by
  have h : ∀ i j : Fin 3, X j i = -X i j := fun i j => by
    have := congrFun (congrFun hX i) j
    simpa [Matrix.transpose_apply] using this
  have h00 : X 0 0 = 0 := by linarith [h 0 0]
  have h11 : X 1 1 = 0 := by linarith [h 1 1]
  have h22 : X 2 2 = 0 := by linarith [h 2 2]
  have h01 : X 0 1 = -X 1 0 := by linarith [h 1 0]
  have h12 : X 1 2 = -X 2 1 := by linarith [h 2 1]
  have h20 : X 2 0 = -X 0 2 := by linarith [h 0 2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew, h00, h11, h22, h01, h12, h20]

private lemma pairing_skew (x y z x' y' z' : ℝ) :
    OMA.S_mo_456313.pairing (skew x y z) (skew x' y' z') = x * x' + y * y' + z * z' := by
  simp [OMA.S_mo_456313.pairing, skew, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma J3_eq_skew : OMA.S_mo_456313.J3 = skew 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_456313.J3, skew]

private lemma resSO2_skew (x y z : ℝ) :
    OMA.S_mo_456313.resSO2 (skew x y z) = z := by
  rw [OMA.S_mo_456313.resSO2, J3_eq_skew, pairing_skew]; ring

private lemma so3_det_and_orth {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    g * gᵀ = 1 ∧ gᵀ * g = 1 ∧ g.det = 1 := by
  rcases hg with ⟨⟨h1, h2⟩, hdet⟩
  exact ⟨h2, h1, hdet⟩

private lemma so3_conj_skew {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x y z : ℝ) :
    g * skew x y z * gᵀ =
      skew (g 0 0 * x + g 0 1 * y + g 0 2 * z)
           (g 1 0 * x + g 1 1 * y + g 1 2 * z)
           (g 2 0 * x + g 2 1 * y + g 2 2 * z) := by
  obtain ⟨_, hTt, hdet⟩ := so3_det_and_orth hg
  -- gᵀ = adjugate g since gᵀ * g = 1 and g.det = 1
  have hadj : gᵀ = g.adjugate := by
    have hmul := Matrix.mul_adjugate g
    rw [hdet, one_smul] at hmul
    calc gᵀ = gᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) := (Matrix.mul_one _).symm
      _ = gᵀ * (g * g.adjugate) := by rw [hmul]
      _ = (gᵀ * g) * g.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * g.adjugate := by rw [hTt]
      _ = g.adjugate := Matrix.one_mul _
  -- Extract the 9 cofactor identities g i j = minor cofactor of g
  have hc : ∀ i j : Fin 3, g i j = g.adjugate j i := fun i j => by
    have := congrFun (congrFun hadj j) i
    simpa [Matrix.transpose_apply] using this
  have h00 : g 0 0 = g 1 1 * g 2 2 - g 1 2 * g 2 1 := by
    rw [hc 0 0]; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; try ring
  have h01 : g 0 1 = -(g 1 0 * g 2 2 - g 1 2 * g 2 0) := by
    rw [hc 0 1]; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; try ring
  have h02 : g 0 2 = g 1 0 * g 2 1 - g 1 1 * g 2 0 := by
    rw [hc 0 2]; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; try ring
  have h10 : g 1 0 = -(g 0 1 * g 2 2 - g 0 2 * g 2 1) := by
    rw [hc 1 0]; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; try ring
  have h11 : g 1 1 = g 0 0 * g 2 2 - g 0 2 * g 2 0 := by
    rw [hc 1 1]; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; try ring
  have h12 : g 1 2 = -(g 0 0 * g 2 1 - g 0 1 * g 2 0) := by
    rw [hc 1 2]; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; try ring
  have h20 : g 2 0 = g 0 1 * g 1 2 - g 0 2 * g 1 1 := by
    rw [hc 2 0]; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; try ring
  have h21 : g 2 1 = -(g 0 0 * g 1 2 - g 0 2 * g 1 0) := by
    rw [hc 2 1]; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; try ring
  have h22 : g 2 2 = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
    rw [hc 2 2]; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; try ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
    (try ring) <;>
    (try linear_combination x * h00 + y * h01 + z * h02) <;>
    (try linear_combination -x * h00 - y * h01 - z * h02) <;>
    (try linear_combination x * h10 + y * h11 + z * h12) <;>
    (try linear_combination -x * h10 - y * h11 - z * h12) <;>
    (try linear_combination x * h20 + y * h21 + z * h22) <;>
    (try linear_combination -x * h20 - y * h21 - z * h22)

private lemma exists_so3_sending_z {a x y z : ℝ} (ha : 0 ≤ a) (hsq : x ^ 2 + y ^ 2 + z ^ 2 = a ^ 2) :
    ∃ g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      g * (a • OMA.S_mo_456313.J3) * gᵀ = skew x y z := by
  by_cases ha0 : a = 0
  · subst ha0
    have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    have hz : z = 0 := by nlinarith
    subst hx hy hz
    refine ⟨1, OneMemClass.one_mem _, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [skew]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    by_cases hr0 : x ^ 2 + y ^ 2 = 0
    · have hx : x = 0 := by nlinarith
      have hy : y = 0 := by nlinarith
      subst hx hy
      have hz_cases : z = a ∨ z = -a := by
        have : (z - a) * (z + a) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rcases hz_cases with rfl | rfl
      · refine ⟨1, OneMemClass.one_mem _, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_456313.J3, skew]
      · let g : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
        have hg : g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
          refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
            (try (ext i j; fin_cases i <;> fin_cases j <;> simp [g, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]))
          simp [g, Matrix.det_fin_three]
        refine ⟨g, hg, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [g, OMA.S_mo_456313.J3, skew, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    · have hr2_pos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
      let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
      have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hr2_pos.le
      let g : Matrix (Fin 3) (Fin 3) ℝ :=
        !![-y / r, -x * z / (a * r), x / a;
            x / r, -y * z / (a * r), y / a;
            0,      r / a,           z / a]
      have hg_orth1 : g * gᵀ = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [g, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
          field_simp [ha_pos.ne', hr_pos.ne'] <;>
          (try simp only [hr_sq]) <;> (try linear_combination x * y * hsq) <;> (try linear_combination -x * y * hsq) <;> (try nlinarith [hr_sq, hsq])
      have hg_orth2 : gᵀ * g = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [g, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
          field_simp [ha_pos.ne', hr_pos.ne'] <;>
          (try simp only [hr_sq]) <;> (try linear_combination x * y * hsq) <;> (try linear_combination -x * y * hsq) <;> (try nlinarith [hr_sq, hsq])
      have hg_det : g.det = 1 := by
        simp [g, Matrix.det_fin_three]
        field_simp [ha_pos.ne', hr_pos.ne']
        nlinarith [hr_sq, hsq]
      have hg : g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨⟨hg_orth2, hg_orth1⟩, hg_det⟩
      refine ⟨g, hg, ?_⟩
      rw [Matrix.mul_smul, Matrix.smul_mul, J3_eq_skew, so3_conj_skew hg 0 0 1]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [g, skew] <;> field_simp [ha_pos.ne'] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_456313.main := by
  have hpart1 : ∀ a : ℝ, 0 ≤ a →
      OMA.S_mo_456313.coadjOrbit a = {X | Xᵀ = -X ∧ OMA.S_mo_456313.pairing X X = a ^ 2} := by
    intro a ha
    ext X
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨h1, h2, _⟩ := so3_det_and_orth hg
      constructor
      · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_smul, J3_eq_skew, skew_transpose]
        simp [Matrix.mul_assoc]
      · have hmul : (g * (a • OMA.S_mo_456313.J3) * gᵀ) * (g * (a • OMA.S_mo_456313.J3) * gᵀ) =
            g * ((a • OMA.S_mo_456313.J3) * (a • OMA.S_mo_456313.J3)) * gᵀ := by
          calc (g * (a • OMA.S_mo_456313.J3) * gᵀ) * (g * (a • OMA.S_mo_456313.J3) * gᵀ)
              = g * (a • OMA.S_mo_456313.J3) * (gᵀ * g) * (a • OMA.S_mo_456313.J3) * gᵀ := by
                simp only [Matrix.mul_assoc]
            _ = g * ((a • OMA.S_mo_456313.J3) * (a • OMA.S_mo_456313.J3)) * gᵀ := by
                rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        dsimp only [OMA.S_mo_456313.pairing]
        rw [hmul, Matrix.trace_mul_cycle, h2, Matrix.one_mul]
        have hJJ : OMA.S_mo_456313.pairing OMA.S_mo_456313.J3 OMA.S_mo_456313.J3 = 1 := by
          rw [J3_eq_skew, pairing_skew]; ring
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        dsimp only [OMA.S_mo_456313.pairing] at hJJ
        linear_combination a ^ 2 * hJJ
    · rintro ⟨hsk, hp⟩
      have hXeq := eq_skew_of_skew hsk
      rw [hXeq, pairing_skew] at hp
      have hsq : X 2 1 ^ 2 + X 0 2 ^ 2 + X 1 0 ^ 2 = a ^ 2 := by linarith
      obtain ⟨g, hg, hgeq⟩ := exists_so3_sending_z ha hsq
      exact ⟨g, hg, hXeq.trans hgeq.symm⟩
  have hpart2 : ∀ a : ℝ, 0 ≤ a →
      OMA.S_mo_456313.resSO2 '' OMA.S_mo_456313.coadjOrbit a = Set.Icc (-a) a := by
    intro a ha
    rw [hpart1 a ha]
    ext z
    constructor
    · rintro ⟨X, ⟨hsk, hp⟩, rfl⟩
      have hXeq := eq_skew_of_skew hsk
      rw [hXeq, pairing_skew] at hp
      rw [hXeq, resSO2_skew]
      constructor <;> nlinarith
    · rintro ⟨hz1, hz2⟩
      have hnn : 0 ≤ a ^ 2 - z ^ 2 := by nlinarith
      refine ⟨skew (Real.sqrt (a ^ 2 - z ^ 2)) 0 z, ⟨skew_transpose _ _ _, ?_⟩, resSO2_skew _ _ _⟩
      rw [pairing_skew]
      nlinarith [Real.sq_sqrt hnn]
  refine ⟨hpart1, hpart2, ?_, ?_⟩
  · -- (3) integer points
    intro a b
    rw [hpart2 (a : ℝ) (Nat.cast_nonneg a), Set.mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · -- (4) fibres are SO(2)-orbits
    intro a X hX Y hY hres
    have hX_abs : X ∈ OMA.S_mo_456313.coadjOrbit |a| := by
      rcases hX with ⟨g, hg, rfl⟩
      by_cases ha : 0 ≤ a
      · rw [abs_of_nonneg ha]; exact ⟨g, hg, rfl⟩
      · push Not at ha
        rw [abs_of_neg ha]
        let g0 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
        have hg0 : g0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
          refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
            (try (ext i j; fin_cases i <;> fin_cases j <;> simp [g0, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]))
          simp [g0, Matrix.det_fin_three]
        refine ⟨g * g0, Submonoid.mul_mem _ hg hg0, ?_⟩
        rw [Matrix.transpose_mul]
        have : g0 * ((-a) • OMA.S_mo_456313.J3) * g0ᵀ = a • OMA.S_mo_456313.J3 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [g0, OMA.S_mo_456313.J3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
        calc g * (a • OMA.S_mo_456313.J3) * gᵀ
            = g * (g0 * ((-a) • OMA.S_mo_456313.J3) * g0ᵀ) * gᵀ := by rw [this]
          _ = g * g0 * ((-a) • OMA.S_mo_456313.J3) * (g0ᵀ * gᵀ) := by simp only [Matrix.mul_assoc]
    have hY_abs : Y ∈ OMA.S_mo_456313.coadjOrbit |a| := by
      rcases hY with ⟨g, hg, rfl⟩
      by_cases ha : 0 ≤ a
      · rw [abs_of_nonneg ha]; exact ⟨g, hg, rfl⟩
      · push Not at ha
        rw [abs_of_neg ha]
        let g0 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
        have hg0 : g0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
          refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
            (try (ext i j; fin_cases i <;> fin_cases j <;> simp [g0, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]))
          simp [g0, Matrix.det_fin_three]
        refine ⟨g * g0, Submonoid.mul_mem _ hg hg0, ?_⟩
        rw [Matrix.transpose_mul]
        have : g0 * ((-a) • OMA.S_mo_456313.J3) * g0ᵀ = a • OMA.S_mo_456313.J3 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [g0, OMA.S_mo_456313.J3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
        calc g * (a • OMA.S_mo_456313.J3) * gᵀ
            = g * (g0 * ((-a) • OMA.S_mo_456313.J3) * g0ᵀ) * gᵀ := by rw [this]
          _ = g * g0 * ((-a) • OMA.S_mo_456313.J3) * (g0ᵀ * gᵀ) := by simp only [Matrix.mul_assoc]
    rw [hpart1 |a| (abs_nonneg a)] at hX_abs hY_abs
    obtain ⟨hXsk, hXp⟩ := hX_abs
    obtain ⟨hYsk, hYp⟩ := hY_abs
    have hXeq := eq_skew_of_skew hXsk
    have hYeq := eq_skew_of_skew hYsk
    set x1 := X 2 1; set y1 := X 0 2; set z1 := X 1 0
    set x2 := Y 2 1; set y2 := Y 0 2; set z2 := Y 1 0
    rw [hXeq, resSO2_skew, hYeq, resSO2_skew] at hres
    have hz : z2 = z1 := hres.symm
    rw [hXeq, pairing_skew] at hXp
    rw [hYeq, pairing_skew, hz] at hYp
    have hR : x1 ^ 2 + y1 ^ 2 = x2 ^ 2 + y2 ^ 2 := by linarith
    by_cases hR0 : x1 ^ 2 + y1 ^ 2 = 0
    · have hx1 : x1 = 0 := by nlinarith
      have hy1 : y1 = 0 := by nlinarith
      have hx2 : x2 = 0 := by nlinarith
      have hy2 : y2 = 0 := by nlinarith
      refine ⟨1, OneMemClass.one_mem _, ?_⟩
      rw [hXeq, hYeq, hx1, hy1, hx2, hy2, hz]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_456313.embSO2, skew, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    · set R2 := x1 ^ 2 + y1 ^ 2
      have hR2_pos : 0 < R2 := lt_of_le_of_ne (by positivity) (Ne.symm hR0)
      let c : ℝ := (x1 * x2 + y1 * y2) / R2
      let s : ℝ := (x1 * y2 - y1 * x2) / R2
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp only [c, s]; field_simp [hR2_pos.ne']; nlinarith [hR]
      let h : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; s, c]
      have hh : h ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [h, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;> linarith
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [h, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;> linarith
        · simp [h, Matrix.det_fin_two]; linarith
      refine ⟨h, hh, ?_⟩
      rw [hXeq, hYeq, hz]
      have hx_rot : c * x1 - s * y1 = x2 := by
        dsimp only [c, s]; field_simp [hR2_pos.ne']; nlinarith [hR]
      have hy_rot : s * x1 + c * y1 = y2 := by
        dsimp only [c, s]; field_simp [hR2_pos.ne']; nlinarith [hR]
      have hemb_so3 : OMA.S_mo_456313.embSO2 h ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_456313.embSO2, h, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
        · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_456313.embSO2, h, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
        · simp [OMA.S_mo_456313.embSO2, h, Matrix.det_fin_three]; linarith
      rw [so3_conj_skew hemb_so3 x1 y1 z1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_456313.embSO2, h, skew, ← hx_rot, ← hy_rot] <;> ring
