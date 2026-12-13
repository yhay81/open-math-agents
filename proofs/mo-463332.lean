import OMAStatements.S_mo_463332
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_463332

private lemma comm_iff {k : Type} [CommRing k] (u : k) (g : Matrix (Fin 2) (Fin 2) k) :
    g * kostant u = kostant u * g ↔ ∃ a b : k, g = centMat u a b := by
  constructor
  · intro h
    refine ⟨g 0 0, g 1 0, ?_⟩
    have h00 := congrFun (congrFun h 0) 0
    have h10 := congrFun (congrFun h 1) 0
    simp only [kostant, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero] at h00 h10
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [centMat, h00, h10, mul_comm]
  · rintro ⟨a, b, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [centMat, kostant, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma centMat_mul {k : Type} [CommRing k] (u a₁ b₁ a₂ b₂ : k) :
    centMat u a₁ b₁ * centMat u a₂ b₂ =
      centMat u (a₁ * a₂ + b₁ * b₂ * u) (a₁ * b₂ + b₁ * a₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma centMat_det {k : Type} [CommRing k] (u a b : k) :
    (centMat u a b).det = a ^ 2 - b ^ 2 * u := by
  rw [centMat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_463332.main := by
  intro k _ u
  refine ⟨comm_iff u, ?_, centMat_det u, ?_⟩
  · intro g₁ g₂ h₁ h₂
    obtain ⟨a₁, b₁, rfl⟩ := (comm_iff u g₁).mp h₁
    obtain ⟨a₂, b₂, rfl⟩ := (comm_iff u g₂).mp h₂
    rw [centMat_mul, centMat_mul]
    congr 1 <;> ring
  · intro v hu h2v
    dsimp only
    obtain ⟨w, hw⟩ := h2v.exists_right_inv
    have h2v_mul : (2 * v) * w = 1 := hw
    have h2_unit : IsUnit (2 : k) := isUnit_iff_exists_inv.mpr ⟨v * w, by linear_combination h2v_mul⟩
    have hv_unit : IsUnit v := isUnit_iff_exists_inv.mpr ⟨2 * w, by linear_combination h2v_mul⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ h
        obtain ⟨a₁, b₁, rfl⟩ := (comm_iff u g₁).mp hg₁
        obtain ⟨a₂, b₂, rfl⟩ := (comm_iff u g₂).mp hg₂
        simp only [centMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Prod.mk.injEq] at h
        rcases h with ⟨hadd, hsub⟩
        have ha : a₁ = a₂ := by
          linear_combination v * w * hadd + v * w * hsub - (a₁ - a₂) * h2v_mul
        have hb : b₁ = b₂ := by
          linear_combination w * hadd - w * hsub - (b₁ - b₂) * h2v_mul
        subst ha; subst hb; rfl
      · rintro ⟨x, y⟩
        let a : k := (x + y) * (v * w)
        let b : k := (x - y) * w
        refine ⟨⟨centMat u a b, (comm_iff u _).mpr ⟨a, b, rfl⟩⟩, ?_⟩
        simp only [centMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Prod.mk.injEq, a, b]
        constructor
        · linear_combination x * h2v_mul
        · linear_combination y * h2v_mul
    · rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
      obtain ⟨a₁, b₁, rfl⟩ := (comm_iff u g₁).mp hg₁
      obtain ⟨a₂, b₂, rfl⟩ := (comm_iff u g₂).mp hg₂
      rw [centMat_mul]
      simp only [centMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Prod.mk.injEq, hu]
      constructor <;> ring
    · rintro ⟨g, hg⟩
      obtain ⟨a, b, rfl⟩ := (comm_iff u g).mp hg
      rw [centMat_det]
      simp only [centMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [hu]
      have hfac : a ^ 2 - b ^ 2 * v ^ 2 = (a + b * v) * (a - b * v) := by ring
      rw [hfac, IsUnit.mul_iff]
