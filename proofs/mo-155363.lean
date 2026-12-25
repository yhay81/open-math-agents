import OMAStatements.S_mo_155363
import Mathlib

open OMA.S_mo_155363 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_155363.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G X _ _ _ _ _ g ⟨x₀, hx₀⟩ hfin hstab
    have hC_closed : IsClosed (Subgroup.centralizer ({g} : Set G) : Set G) := by
      have heq : (Subgroup.centralizer ({g} : Set G) : Set G) = {h : G | g * h = h * g} := by
        ext h; simp [Subgroup.mem_centralizer_iff]
      rw [heq]
      exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    have hsub : (Subgroup.centralizer ({g} : Set G) : Set G) ⊆
        ⋃ y ∈ fixSet (X := X) g, {h : G | h • x₀ = y} := by
      intro h hh
      have hcomm : g * h = h * g := by
        simpa [Subgroup.mem_centralizer_iff] using hh
      have hfix : h • x₀ ∈ fixSet (X := X) g := by
        change g • (h • x₀) = h • x₀
        rw [← mul_smul, hcomm, mul_smul, hx₀]
      exact Set.mem_biUnion hfix rfl
    have hcomp_fib : ∀ y ∈ fixSet (X := X) g, IsCompact {h : G | h • x₀ = y} := by
      intro y _
      by_cases hne : ∃ h₀ : G, h₀ • x₀ = y
      · obtain ⟨h₀, hh₀⟩ := hne
        have heq : {h : G | h • x₀ = y} =
            (fun s : G => h₀ * s) '' (MulAction.stabilizer G x₀ : Set G) := by
          ext h; constructor
          · intro hh
            refine ⟨h₀⁻¹ * h, ?_, by simp⟩
            change (h₀⁻¹ * h) • x₀ = x₀
            rw [mul_smul, hh, ← hh₀, inv_smul_smul]
          · rintro ⟨s, hs, rfl⟩
            change (h₀ * s) • x₀ = y
            rw [mul_smul, show s • x₀ = x₀ from hs, hh₀]
        rw [heq]
        exact (hstab x₀).image (continuous_const.mul continuous_id)
      · push_neg at hne
        have hemp : {h : G | h • x₀ = y} = ∅ := Set.eq_empty_of_forall_notMem hne
        rw [hemp]; exact isCompact_empty
    exact (hfin.isCompact_biUnion hcomp_fib).of_isClosed_subset hC_closed hsub
  · intro K _ h
    constructor
    · rintro ⟨hdet, hcomm⟩
      have h00 := congr_fun (congr_fun hcomm 0) 0
      have h01 := congr_fun (congr_fun hcomm 0) 1
      have h10 := congr_fun (congr_fun hcomm 1) 0
      have h11 := congr_fun (congr_fun hcomm 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, mul_zero, mul_one, mul_neg, zero_mul, one_mul,
        neg_mul, add_zero, zero_add] at h00 h01 h10 h11
      rw [Matrix.det_fin_two] at hdet
      have h00' : h 0 1 = -h 1 0 := h00
      have h01' : h 1 1 = h 0 0 := neg_inj.mp h01.symm
      refine ⟨h 0 0, h 1 0, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [h00', h01']
      · rw [h01', h00'] at hdet; linear_combination hdet
    · rintro ⟨a, b, rfl, hab⟩
      refine ⟨?_, ?_⟩
      · rw [Matrix.det_fin_two]; simp; linear_combination hab
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro K Γ₀ _ _ v hani a b hab
    have hmax : max (v (a ^ 2)) (v (b ^ 2)) = 1 := by
      rw [← hani a b, hab, map_one]
    have ha2 : v a ^ 2 ≤ 1 := by
      rw [← map_pow]; exact (le_max_left _ _).trans hmax.le
    have hb2 : v b ^ 2 ≤ 1 := by
      rw [← map_pow]; exact (le_max_right _ _).trans hmax.le
    constructor
    · by_contra hlt; push_neg at hlt
      have hgt : 1 < v a ^ 2 := by
        rw [sq]; exact one_lt_mul_of_lt_of_le hlt hlt.le
      exact not_lt_of_ge ha2 hgt
    · by_contra hlt; push_neg at hlt
      have hgt : 1 < v b ^ 2 := by
        rw [sq]; exact one_lt_mul_of_lt_of_le hlt hlt.le
      exact not_lt_of_ge hb2 hgt
  · intro p hp hp4 a b hab
    have hnsq : ¬ IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    have hb0 : b = 0 := by
      by_contra hb
      apply hnsq
      refine ⟨a * b⁻¹, ?_⟩
      have hsq : a ^ 2 = -b ^ 2 := eq_neg_of_add_eq_zero_left hab
      calc (-1 : ZMod p) = -(b ^ 2 * (b⁻¹) ^ 2) := by
            rw [← mul_pow, mul_inv_cancel₀ hb, one_pow]
        _ = (-b ^ 2) * (b⁻¹) ^ 2 := by ring
        _ = a ^ 2 * (b⁻¹) ^ 2 := by rw [← hsq]
        _ = a * b⁻¹ * (a * b⁻¹) := by ring
    subst hb0
    have ha2 : a ^ 2 = 0 := by simpa using hab
    exact ⟨sq_eq_zero_iff.mp ha2, rfl⟩
  · intro K _ lam hlam hsq h
    constructor
    · rintro ⟨hdet, hcomm⟩
      have h01 := congr_fun (congr_fun hcomm 0) 1
      have h10 := congr_fun (congr_fun hcomm 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, mul_zero, zero_mul, add_zero, zero_add] at h01 h10
      have hdiff : lam - lam⁻¹ ≠ 0 := by
        intro hz
        have heq : lam = lam⁻¹ := sub_eq_zero.mp hz
        apply hsq
        rw [sq]; conv_rhs => rw [← mul_inv_cancel₀ hlam]
        exact congr_arg (lam * ·) heq
      have h01z : h 0 1 = 0 := by
        have hm : h 0 1 * (lam - lam⁻¹) = 0 := by linear_combination -h01
        exact (mul_eq_zero.mp hm).resolve_right hdiff
      have h10z : h 1 0 = 0 := by
        have hm : h 1 0 * (lam - lam⁻¹) = 0 := by linear_combination h10
        exact (mul_eq_zero.mp hm).resolve_right hdiff
      rw [Matrix.det_fin_two, h01z, h10z, mul_zero, sub_zero] at hdet
      have ha0 : h 0 0 ≠ 0 := left_ne_zero_of_mul (hdet.symm ▸ one_ne_zero)
      have h11 : h 1 1 = (h 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
      refine ⟨h 0 0, ha0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01z, h10z, h11]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ ha]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro K Γ₀ _ _ v pi hpi n
    have hpi0 : pi ≠ 0 := by
      intro h0; rw [h0, map_zero] at hpi
      exact not_lt_of_ge zero_le' hpi
    have hpin0 : pi ^ n ≠ 0 := pow_ne_zero n hpi0
    refine ⟨!![pi ^ n, 0; 0, (pi ^ n)⁻¹], ?_, ?_, map_pow v pi n, ?_⟩
    · rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ hpin0]
    · intro lam; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · intro hn
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        map_pow]
      clear hpin0
      induction n with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa using hpi
        | succ k' =>
          have h1 : 1 < v pi ^ (k' + 1) := ih (Nat.succ_pos _)
          rw [pow_succ]
          exact one_lt_mul_of_lt_of_le h1 hpi.le
