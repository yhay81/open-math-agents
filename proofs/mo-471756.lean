import OMAStatements.S_mo_471756
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma comm_iff {F : Type} [Field F] (A B : Matrix (Fin 2) (Fin 2) F) :
    A * B = B * A ↔
      A 0 1 * B 1 0 = B 0 1 * A 1 0 ∧
      (A 0 0 - A 1 1) * B 0 1 = A 0 1 * (B 0 0 - B 1 1) ∧
      A 1 0 * (B 0 0 - B 1 1) = (A 0 0 - A 1 1) * B 1 0 := by
  constructor
  · intro h
    have h00 : (A * B) 0 0 = (B * A) 0 0 := congrFun (congrFun h 0) 0
    have h01 : (A * B) 0 1 = (B * A) 0 1 := congrFun (congrFun h 0) 1
    have h10 : (A * B) 1 0 = (B * A) 1 0 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
    exact ⟨by linear_combination h00, by linear_combination h01, by linear_combination h10⟩
  · intro ⟨h1, h2, h3⟩
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination -h1

private lemma centralizer_card_nonscalar {F : Type} [Field F] [Fintype F]
    (A : Matrix (Fin 2) (Fin 2) F)
    (hns : ¬ (A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1)) :
    Nat.card {B : Matrix (Fin 2) (Fin 2) F // A * B = B * A} = (Fintype.card F) ^ 2 := by
  let φ : F × F → {B : Matrix (Fin 2) (Fin 2) F // A * B = B * A} :=
    fun c => ⟨c.1 • (1 : Matrix (Fin 2) (Fin 2) F) + c.2 • A, by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨c₀, c₁⟩ ⟨d₀, d₁⟩ heq
      have hm : c₀ • (1 : Matrix (Fin 2) (Fin 2) F) + c₁ • A =
          d₀ • (1 : Matrix (Fin 2) (Fin 2) F) + d₁ • A := congrArg Subtype.val heq
      have h00 := congrFun (congrFun hm 0) 0
      have h01 := congrFun (congrFun hm 0) 1
      have h10 := congrFun (congrFun hm 1) 0
      have h11 := congrFun (congrFun hm 1) 1
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, mul_one, mul_zero, zero_add] at h00 h01 h10 h11
      have hc₁ : c₁ = d₁ := by
        by_cases hA01 : A 0 1 ≠ 0
        · exact mul_right_cancel₀ hA01 (by linear_combination h01)
        · push Not at hA01
          by_cases hA10 : A 1 0 ≠ 0
          · exact mul_right_cancel₀ hA10 (by linear_combination h10)
          · push Not at hA10
            have hA00 : A 0 0 - A 1 1 ≠ 0 := by
              intro hsub
              exact hns ⟨hA01, hA10, sub_eq_zero.mp hsub⟩
            exact mul_right_cancel₀ hA00 (by linear_combination h00 - h11)
      have hc₀ : c₀ = d₀ := by linear_combination h00 - A 0 0 * hc₁
      exact Prod.ext hc₀ hc₁
    · rintro ⟨B, hB⟩
      obtain ⟨h1, h2, h3⟩ := (comm_iff A B).mp hB
      by_cases hA01 : A 0 1 ≠ 0
      · refine ⟨(B 1 1 - (B 0 1 / A 0 1) * A 1 1, B 0 1 / A 0 1), Subtype.ext ?_⟩
        ext i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp only [φ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
            smul_eq_mul, mul_one, mul_zero, zero_add]
        · field_simp [hA01]; linear_combination h2
        · field_simp [hA01]
        · field_simp [hA01]; linear_combination -h1
        · ring
      · push Not at hA01
        by_cases hA10 : A 1 0 ≠ 0
        · refine ⟨(B 1 1 - (B 1 0 / A 1 0) * A 1 1, B 1 0 / A 1 0), Subtype.ext ?_⟩
          ext i j
          rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            simp only [φ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
              Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
              Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
              smul_eq_mul, mul_one, mul_zero, zero_add]
          · field_simp [hA10]; linear_combination -h3
          · field_simp [hA10]; linear_combination h1
          · field_simp [hA10]
          · ring
        · push Not at hA10
          have hA00 : A 0 0 - A 1 1 ≠ 0 := fun h => hns ⟨hA01, hA10, sub_eq_zero.mp h⟩
          have hB01 : B 0 1 = 0 := by
            rw [hA01, zero_mul] at h2
            exact (mul_eq_zero.mp h2).resolve_left hA00
          have hB10 : B 1 0 = 0 := by
            rw [hA10, zero_mul] at h3
            exact (mul_eq_zero.mp h3.symm).resolve_left hA00
          refine ⟨(B 1 1 - ((B 0 0 - B 1 1) / (A 0 0 - A 1 1)) * A 1 1,
            (B 0 0 - B 1 1) / (A 0 0 - A 1 1)), Subtype.ext ?_⟩
          ext i j
          rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            simp only [φ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
              Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
              Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
              smul_eq_mul, mul_one, mul_zero, zero_add, hA01, hA10, hB01, hB10]
          · field_simp [hA00]; ring
          · ring
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod, Nat.card_eq_fintype_card, sq]

theorem OMA.solution : type_of% @OMA.S_mo_471756.main := by
  intro F _ _
  classical
  set q : ℕ := Fintype.card F
  have hmat_card : Fintype.card (Matrix (Fin 2) (Fin 2) F) = q ^ 4 := by
    change Fintype.card (Fin 2 → Fin 2 → F) = q ^ 4
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
    ring
  let isScalar : Matrix (Fin 2) (Fin 2) F → Prop :=
    fun A => A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1
  have hsc_card : (Finset.univ.filter isScalar).card = q := by
    have hbij : Finset.univ.filter isScalar =
        Finset.univ.image (fun c : F => c • (1 : Matrix (Fin 2) (Fin 2) F)) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, isScalar]
      constructor
      · intro ⟨h01, h10, h00⟩
        refine ⟨A 0 0, ?_⟩
        ext i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [Matrix.one_apply_eq, Matrix.one_apply_ne, h01, h10, h00]
      · rintro ⟨c, rfl⟩
        simp [Matrix.one_apply_eq, Matrix.one_apply_ne]
    rw [hbij, Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro c d h
      have h00 := congrFun (congrFun h 0) 0
      simpa using h00
  have hfiber : Nat.card {p : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F // p.1 * p.2 = p.2 * p.1} =
      ∑ A : Matrix (Fin 2) (Fin 2) F, Nat.card {B : Matrix (Fin 2) (Fin 2) F // A * B = B * A} := by
    rw [Nat.card_eq_fintype_card]
    simp_rw [Nat.card_eq_fintype_card]
    have heq : {p : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F // p.1 * p.2 = p.2 * p.1} ≃
        Σ A : Matrix (Fin 2) (Fin 2) F, {B : Matrix (Fin 2) (Fin 2) F // A * B = B * A} := {
      toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
  rw [hfiber, ← Finset.sum_filter_add_sum_filter_not Finset.univ isScalar]
  have hsum_sc : ∑ A ∈ Finset.univ.filter isScalar,
      Nat.card {B : Matrix (Fin 2) (Fin 2) F // A * B = B * A} = q * q ^ 4 := by
    have hterm : ∀ A ∈ Finset.univ.filter isScalar,
        Nat.card {B : Matrix (Fin 2) (Fin 2) F // A * B = B * A} = q ^ 4 := by
      intro A hA
      have ⟨h01, h10, h00⟩ := (Finset.mem_filter.mp hA).2
      have hcomm : ∀ B : Matrix (Fin 2) (Fin 2) F, A * B = B * A := by
        intro B
        rw [comm_iff]
        simp [h01, h10, h00]
      have heq : {B : Matrix (Fin 2) (Fin 2) F // A * B = B * A} ≃ Matrix (Fin 2) (Fin 2) F := {
        toFun := Subtype.val
        invFun := fun B => ⟨B, hcomm B⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, hmat_card]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hsc_card]
  have hsum_ns : ∑ A ∈ Finset.univ.filter (fun A => ¬ isScalar A),
      Nat.card {B : Matrix (Fin 2) (Fin 2) F // A * B = B * A} = (q ^ 4 - q) * q ^ 2 := by
    have hterm : ∀ A ∈ Finset.univ.filter (fun A => ¬ isScalar A),
        Nat.card {B : Matrix (Fin 2) (Fin 2) F // A * B = B * A} = q ^ 2 := by
      intro A hA
      exact centralizer_card_nonscalar A (Finset.mem_filter.mp hA).2
    have hns_card : (Finset.univ.filter (fun A => ¬ isScalar A)).card = q ^ 4 - q := by
      have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := isScalar)
      rw [hsc_card, Finset.card_univ, hmat_card] at hadd
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hns_card]
  rw [hsum_sc, hsum_ns]
  have hq : 1 ≤ q := Fintype.card_pos
  have hle1 : q ≤ q ^ 4 := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ 4 := Nat.pow_le_pow_right hq (by decide)
  have hle2 : q ^ 3 ≤ q ^ 6 + q ^ 5 := by
    calc q ^ 3 ≤ q ^ 6 := Nat.pow_le_pow_right hq (by decide)
      _ ≤ q ^ 6 + q ^ 5 := Nat.le_add_right _ _
  zify [hle1, hle2]
  ring
