import OMAStatements.S_mo_362416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_362416.main := by
  constructor
  · intro n A v hderiv
    have hnonpos : ∀ s : ℝ, deriv A s ≤ 0 := by
      intro s
      rw [(hderiv s).deriv]
      have : 0 ≤ ∑ i : Fin n, v s i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hdiff : Differentiable ℝ A := fun s => (hderiv s).differentiableAt
    have hanti : Antitone A := antitone_of_deriv_nonpos hdiff hnonpos
    refine ⟨hanti, ?_⟩
    intro T hT hper
    have hconst : ∀ s t : ℝ, A s = A t := by
      intro s t
      have haux : ∀ a b : ℝ, a ≤ b → A a = A b := by
        intro a b hab
        have hstep : ∀ k : ℕ, A (a + (k : ℝ) * T) = A a := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
              have harg : a + ((k + 1 : ℕ) : ℝ) * T = (a + (k : ℝ) * T) + T := by
                push_cast; ring
              rw [harg, hper, ih]
        obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / T)
        have hbk : b ≤ a + (k : ℝ) * T := by
          have := (div_lt_iff₀ hT).mp hk
          linarith
        have h1 : A b ≤ A a := hanti hab
        have h2 : A (a + (k : ℝ) * T) ≤ A b := hanti hbk
        rw [hstep k] at h2
        linarith
      rcases le_total s t with hst | hts
      · exact haux s t hst
      · exact (haux t s hts).symm
    refine ⟨hconst, ?_⟩
    intro s
    have hzero_deriv : deriv A s = 0 := by
      have : A = fun _ => A 0 := funext fun t => hconst t 0
      rw [this, deriv_const]
    rw [(hderiv s).deriv] at hzero_deriv
    have hsum0 : ∑ i : Fin n, v s i ^ 2 = 0 := by linarith
    funext i
    have hle : v s i ^ 2 ≤ ∑ j : Fin n, v s j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v s j)) (Finset.mem_univ i)
    have hsq0 : v s i ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  · intro n d act hdd hdec
    refine ⟨?_, ?_⟩
    · intro x
      rw [Matrix.mulVec_mulVec, hdd, Matrix.zero_mulVec]
    · intro c x hx i hi
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : d i j = 0
      · simp [hij]
      · have hlt : act i < act j := hdec i j hij
        rw [hx j (lt_trans hi hlt), mul_zero]
