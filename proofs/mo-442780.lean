import OMAStatements.S_mo_442780
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases

private noncomputable def rot2 (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    if i = 0 ∧ j = 0 then Real.cos α
    else if i = 0 ∧ j = 1 then -Real.sin α
    else if i = 1 ∧ j = 0 then Real.sin α
    else Real.cos α

private lemma rot2_zero : rot2 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2]

private lemma rot2_mul (α β : ℝ) : rot2 α * rot2 β = rot2 (α + β) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [rot2, Real.cos_add, Real.sin_add] <;> ring

private lemma rot2_pow (α : ℝ) (n : ℕ) : (rot2 α) ^ n = rot2 ((n : ℝ) * α) := by
  induction n with
  | zero =>
    simp [rot2_zero]
  | succ k ih =>
    rw [pow_succ, ih, rot2_mul]
    congr 1
    push_cast
    ring

private lemma rot2_eq_one_iff (α : ℝ) :
    rot2 α = 1 ↔ ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = α := by
  constructor
  · intro h
    have h00 : rot2 α 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun h 0) 0
    simp [rot2] at h00
    exact (Real.cos_eq_one_iff α).mp h00
  · rintro ⟨k, rfl⟩
    ext i j
    have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 :=
      (Real.cos_eq_one_iff _).mpr ⟨k, rfl⟩
    have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      have h1 := Real.sin_sq_add_cos_sq ((k : ℝ) * (2 * Real.pi))
      rw [hcos] at h1
      nlinarith [sq_nonneg (Real.sin ((k : ℝ) * (2 * Real.pi)))]
    fin_cases i <;> fin_cases j <;> simp [rot2, hcos, hsin]

theorem OMA.solution : type_of% @OMA.S_mo_442780.main := by
  intro θ
  dsimp only
  set R0 : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
  set Rθ : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i j =>
      if i = 0 ∧ j = 0 then Real.cos (2 * θ)
      else if i = 0 ∧ j = 1 then Real.sin (2 * θ)
      else if i = 1 ∧ j = 0 then Real.sin (2 * θ)
      else -Real.cos (2 * θ)
  have hR0 : R0 * R0 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [R0]
  have hRθ : Rθ * Rθ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hsc := Real.sin_sq_add_cos_sq (2 * θ)
    fin_cases i <;> fin_cases j <;> simp [Rθ] <;> nlinarith
  have hprod : Rθ * R0 = rot2 (2 * θ) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Rθ, R0, rot2]
  have hord : (∃ n : ℕ, 0 < n ∧ (Rθ * R0) ^ n = 1) ↔ ∃ q : ℚ, θ = (q : ℝ) * Real.pi := by
    rw [hprod]
    constructor
    · rintro ⟨n, hn, hpow⟩
      rw [rot2_pow, rot2_eq_one_iff] at hpow
      obtain ⟨k, hk⟩ := hpow
      refine ⟨(k : ℚ) / (n : ℚ), ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      push_cast
      field_simp [hn0]
      linarith
    · rintro ⟨q, rfl⟩
      refine ⟨q.den, q.pos, ?_⟩
      rw [rot2_pow, rot2_eq_one_iff]
      refine ⟨q.num, ?_⟩
      have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
      have hden0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.pos)
      rw [hq]
      field_simp [hden0]
  have hfin : (Set.range (fun n : ℕ => (Rθ * R0) ^ n)).Finite ↔ ∃ q : ℚ, θ = (q : ℝ) * Real.pi := by
    rw [← hord]
    constructor
    · intro hfinite
      by_contra hno
      have hinj : Function.Injective (fun n : ℕ => (Rθ * R0) ^ n) := by
        intro a b hab
        dsimp only at hab
        by_contra hne
        have hlt_or : a < b ∨ b < a := Nat.lt_or_gt.mp hne
        have hstep : ∀ x y : ℕ, x < y → (Rθ * R0) ^ x = (Rθ * R0) ^ y → False := by
          intro x y hxy heq
          rw [hprod, rot2_pow, rot2_pow] at heq
          have hmul := congrArg (fun M => rot2 (-((x : ℝ) * (2 * θ))) * M) heq
          rw [rot2_mul, rot2_mul] at hmul
          have hleft : -((x : ℝ) * (2 * θ)) + (x : ℝ) * (2 * θ) = 0 := by ring
          have hright : -((x : ℝ) * (2 * θ)) + (y : ℝ) * (2 * θ) = ((y - x : ℕ) : ℝ) * (2 * θ) := by
            rw [Nat.cast_sub (le_of_lt hxy)]
            ring
          rw [hleft, rot2_zero, hright] at hmul
          exact hno ⟨y - x, Nat.sub_pos_of_lt hxy, by rw [hprod, rot2_pow]; exact hmul.symm⟩
        rcases hlt_or with hlt | hgt
        · exact hstep a b hlt hab
        · exact hstep b a hgt hab.symm
      exact (Set.infinite_range_of_injective hinj) hfinite
    · rintro ⟨n, hn, hpow⟩
      have hsub : Set.range (fun m : ℕ => (Rθ * R0) ^ m) ⊆
          (fun k : Fin n => (Rθ * R0) ^ (k : ℕ)) '' Set.univ := by
        rintro _ ⟨m, rfl⟩
        refine ⟨⟨m % n, Nat.mod_lt m hn⟩, Set.mem_univ _, ?_⟩
        dsimp only
        have hdiv : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hpow, one_pow, one_mul]
      exact (Set.finite_univ.image _).subset hsub
  exact ⟨hR0, hRθ, hfin, hord⟩
