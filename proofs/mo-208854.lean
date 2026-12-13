import OMAStatements.S_mo_208854
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Proof of the complex interpolation exponent identities and quantitative non-equivalence of
`F(L^r)` and `L^{2/θ}` via Walsh–Hadamard bent functions on `(Fin k → Bool) × (Fin k → Bool)`.
-/

private def walshChi {k : ℕ} (x y : Fin k → Bool) : ℝ :=
  ∏ i : Fin k, if (x i && y i) then (-1 : ℝ) else 1

private lemma abs_walshChi {k : ℕ} (x y : Fin k → Bool) : |walshChi x y| = 1 := by
  unfold walshChi
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> cases y i <;> norm_num

private lemma walshChi_mul_left {k : ℕ} (x₁ x₂ y : Fin k → Bool) :
    walshChi x₁ y * walshChi x₂ y = walshChi (fun i => xor (x₁ i) (x₂ i)) y := by
  unfold walshChi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> cases hy : y i <;> simp [hx1, hx2, hy]

private lemma sum_walshChi {k : ℕ} (v : Fin k → Bool) :
    ∑ y : Fin k → Bool, walshChi v y =
      if v = (fun _ => false) then (2 : ℝ) ^ k else 0 := by
  unfold walshChi
  rw [← Fintype.prod_sum (fun i b => if (v i && b) then (-1 : ℝ) else 1)]
  by_cases hv : v = (fun _ => false)
  · subst hv
    simp only [↓reduceIte, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Fintype.sum_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp only [hv, ↓reduceIte]
    have hex : ∃ i : Fin k, v i = true := by
      by_contra h
      push Not at h
      apply hv
      funext i
      cases hvi : v i with
      | false => rfl
      | true => exact absurd hvi (h i)
    obtain ⟨i₀, hi₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    simp [hi₀]

private lemma walshHat_bent {k : ℕ} (ξ : (Fin k → Bool) × (Fin k → Bool)) :
    ((4 : ℝ) ^ k)⁻¹ *
      ∑ q : (Fin k → Bool) × (Fin k → Bool),
        walshChi q.1 q.2 * walshChi ξ.1 q.1 * walshChi ξ.2 q.2 =
      ((2 : ℝ) ^ k)⁻¹ * walshChi ξ.1 ξ.2 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin k → Bool,
      (∑ y : Fin k → Bool, walshChi x y * walshChi ξ.1 x * walshChi ξ.2 y) =
        walshChi ξ.1 x * (if x = ξ.2 then (2 : ℝ) ^ k else 0) := by
    intro x
    have h1 : ∀ y : Fin k → Bool,
        walshChi x y * walshChi ξ.1 x * walshChi ξ.2 y =
          walshChi ξ.1 x * walshChi (fun i => xor (x i) (ξ.2 i)) y := by
      intro y
      rw [← walshChi_mul_left]
      ring
    simp_rw [h1, ← Finset.mul_sum, sum_walshChi]
    congr 1
    have hiff : (fun i => xor (x i) (ξ.2 i)) = (fun _ => false) ↔ x = ξ.2 := by
      constructor
      · intro h
        funext i
        have hi := congr_fun h i
        cases hx : x i <;> cases hξ : ξ.2 i <;> simp [hx, hξ] at hi ⊢
      · intro h
        subst h
        funext i
        cases ξ.2 i <;> rfl
    simp [hiff]
  simp_rw [hinner]
  rw [Finset.sum_eq_single ξ.2]
  · simp only [↓reduceIte]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [h4]
    have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  · intro x _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ ξ.2) h

theorem OMA.solution : type_of% @OMA.S_mo_208854.main := by
  intro θ hθ0 hθ1
  dsimp only
  set r : ℝ := 2 / (2 - θ)
  set p : ℝ := 2 / θ
  have h2mθ : 0 < 2 - θ := by linarith
  have hr_gt1 : 1 < r := by
    dsimp only [r]
    rw [one_lt_div h2mθ]
    linarith
  have hr_lt2 : r < 2 := by
    dsimp only [r]
    rw [div_lt_iff₀ h2mθ]
    linarith
  have hp_gt2 : 2 < p := by
    dsimp only [p]
    rw [lt_div_iff₀ hθ0]
    linarith
  have hinv_r : 1 / r = (1 - θ) / 1 + θ / 2 := by
    dsimp only [r]
    field_simp
    ring
  have hconj : 1 / r + 1 / p = 1 := by
    dsimp only [r, p]
    field_simp
    ring
  refine ⟨⟨hr_gt1, hr_lt2, hp_gt2, hinv_r, hconj⟩, ?_, ?_⟩
  · intro k
    have hcard : (Fintype.card ((Fin k → Bool) × (Fin k → Bool)) : ℝ) = (4 : ℝ) ^ k := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_pow]
      norm_num
    have hf_abs : ∀ q : (Fin k → Bool) × (Fin k → Bool), |walshChi q.1 q.2| = 1 :=
      fun q => abs_walshChi q.1 q.2
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hr_pos : 0 < r := by linarith
    have hp_pos : 0 < p := by linarith
    refine ⟨?_, ?_, ?_⟩
    · -- L^p norm = 1
      have hsum : (∑ q : (Fin k → Bool) × (Fin k → Bool), |walshChi q.1 q.2| ^ p) = (4 : ℝ) ^ k := by
        simp_rw [hf_abs, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact hcard
      change (((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool), |walshChi q.1 q.2| ^ p) ^ (1 / p) = 1
      rw [hsum, inv_mul_cancel₀ (ne_of_gt h4pos), Real.one_rpow]
    · -- Plancherel
      change (∑ ξ : (Fin k → Bool) × (Fin k → Bool),
          |((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool),
            walshChi q.1 q.2 * walshChi ξ.1 q.1 * walshChi ξ.2 q.2| ^ 2) =
        ((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool), |walshChi q.1 q.2| ^ 2
      have hhat_abs : ∀ ξ : (Fin k → Bool) × (Fin k → Bool),
          |((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool),
            walshChi q.1 q.2 * walshChi ξ.1 q.1 * walshChi ξ.2 q.2| = ((2 : ℝ) ^ k)⁻¹ := by
        intro ξ
        rw [walshHat_bent ξ, abs_mul, abs_walshChi, mul_one,
            abs_of_pos (inv_pos.mpr h2pos)]
      simp_rw [hhat_abs, hf_abs, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, hcard]
      rw [inv_mul_cancel₀ (ne_of_gt h4pos)]
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      rw [h4]
      have h2ne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2pos
      field_simp
    · -- ℓ^r norm = 2^(k * (1 - θ))
      change (∑ ξ : (Fin k → Bool) × (Fin k → Bool),
          |((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool),
            walshChi q.1 q.2 * walshChi ξ.1 q.1 * walshChi ξ.2 q.2| ^ r) ^ (1 / r) =
        (2 : ℝ) ^ ((k : ℝ) * (1 - θ))
      have hhat_abs : ∀ ξ : (Fin k → Bool) × (Fin k → Bool),
          |((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool),
            walshChi q.1 q.2 * walshChi ξ.1 q.1 * walshChi ξ.2 q.2| = ((2 : ℝ) ^ k)⁻¹ := by
        intro ξ
        rw [walshHat_bent ξ, abs_mul, abs_walshChi, mul_one,
            abs_of_pos (inv_pos.mpr h2pos)]
      simp_rw [hhat_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      have h4pow : (4 : ℝ) ^ k = (2 : ℝ) ^ ((2 : ℝ) * (k : ℝ)) := by
        have h1 : (4 : ℝ) ^ k = ((2 : ℝ) ^ (2 : ℕ)) ^ k := by norm_num
        rw [h1, ← pow_mul, ← Real.rpow_natCast]
        push_cast
        rfl
      have h2inv : (((2 : ℝ) ^ k)⁻¹) ^ r = (2 : ℝ) ^ (-(k : ℝ) * r) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h4pow, h2inv, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      have h2_div_r : 2 / r = 2 - θ := by
        dsimp only [r]
        field_simp
      have hrne : r ≠ 0 := ne_of_gt hr_pos
      calc ((2 : ℝ) * (k : ℝ) + -(k : ℝ) * r) * (1 / r)
          = (k : ℝ) * (2 / r - 1) := by field_simp; ring
        _ = (k : ℝ) * (1 - θ) := by rw [h2_div_r]; ring
  · -- Unboundedness as k → ∞
    intro C
    have h1mθ : 0 < 1 - θ := by linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - θ))
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨m * n, ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) * (1 - θ) := by
      have h := (div_lt_iff₀ h1mθ).mp hm
      linarith
    have hexp : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) * (1 - θ) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h2n : (n : ℝ) < (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      have hnat : n < 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast hnat
    have hmono : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ (((m * n : ℕ) : ℝ) * (1 - θ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    linarith
