import OMAStatements.S_mo_483823
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Factorial.Basic

open OMA.S_mo_483823

namespace OMA.P_mo_483823

theorem iteratedDeriv_sub_pow_eq (a : ℝ) (k r : ℕ) :
    iteratedDeriv r (fun s : ℝ => (s - a) ^ k) =
      if r ≤ k then fun s => (Nat.descFactorial k r : ℝ) * (s - a) ^ (k - r) else 0 := by
  induction r with
  | zero =>
    funext s
    simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    by_cases hrk : r + 1 ≤ k
    · have hr : r ≤ k := Nat.le_of_succ_le hrk
      rw [if_pos hr, if_pos hrk]
      funext s
      have hderiv : HasDerivAt (fun s : ℝ => (s - a) ^ (k - r))
          (((k - r : ℕ) : ℝ) * (s - a) ^ (k - r - 1)) s := by
        have h1 : HasDerivAt (fun s : ℝ => s - a) 1 s := (hasDerivAt_id s).sub_const a
        have h2 := (hasDerivAt_pow (k - r) (s - a)).comp s h1
        rw [mul_one] at h2
        exact h2
      have hmul : HasDerivAt (fun s : ℝ => (Nat.descFactorial k r : ℝ) * (s - a) ^ (k - r))
          ((Nat.descFactorial k r : ℝ) * (((k - r : ℕ) : ℝ) * (s - a) ^ (k - r - 1))) s :=
        hderiv.const_mul (Nat.descFactorial k r : ℝ)
      rw [hmul.deriv]
      have hsub : k - r - 1 = k - (r + 1) := by omega
      rw [hsub, Nat.descFactorial_succ]
      push_cast
      ring
    · rw [if_neg hrk]
      by_cases hr : r ≤ k
      · have heq : r = k := by omega
        subst heq
        rw [if_pos le_rfl]
        funext s
        simp [deriv_const]
      · rw [if_neg hr]
        funext s
        simp

theorem iteratedDeriv_sub_pow_at (a : ℝ) (k r : ℕ) :
    iteratedDeriv r (fun s : ℝ => (s - a) ^ k) a =
      if r = k then (k.factorial : ℝ) else 0 := by
  rw [iteratedDeriv_sub_pow_eq]
  by_cases heq : r = k
  · subst heq
    simp [Nat.descFactorial_self]
  · rw [if_neg heq]
    by_cases hle : r ≤ k
    · rw [if_pos hle]
      have hpos : k - r ≠ 0 := by omega
      simp [zero_pow hpos]
    · rw [if_neg hle]
      rfl

theorem iteratedDeriv_const_mul_field (c : ℝ) (f : ℝ → ℝ) (r : ℕ) :
    iteratedDeriv r (fun s => c * f s) = fun s => c * iteratedDeriv r f s := by
  induction r with
  | zero =>
    funext s
    simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext s
    exact deriv_const_mul_field c

theorem iteratedDeriv_mul_const_field (c : ℝ) (f : ℝ → ℝ) (r : ℕ) :
    iteratedDeriv r (fun s => f s * c) = fun s => iteratedDeriv r f s * c := by
  have h : (fun s => f s * c) = fun s => c * f s := funext fun s => mul_comm _ _
  rw [h, iteratedDeriv_const_mul_field]
  funext s
  exact mul_comm _ _

theorem contDiff_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv r f) := by
  induction r with
  | zero =>
    simpa [iteratedDeriv_zero] using hf
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have heq : deriv (iteratedDeriv r f) = fun x => fderiv ℝ (iteratedDeriv r f) x 1 :=
      funext fun x => ((ih.differentiable (by simp) x).hasFDerivAt.hasDerivAt).deriv
    rw [heq]
    have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (iteratedDeriv r f)) := by
      have := ih.contDiffOn.fderiv_of_isOpen isOpen_univ (m := (⊤ : ℕ∞)) (by simp)
      rwa [contDiffOn_univ] at this
    exact hfd.clm_apply contDiff_const

theorem iteratedDeriv_sum_smooth {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) (r : ℕ) :
    iteratedDeriv r (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, iteratedDeriv r (f i) x := by
  induction r with
  | zero =>
    funext x
    simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have hdiff : ∀ i ∈ s, DifferentiableAt ℝ (iteratedDeriv r (f i)) x :=
      fun i hi => (contDiff_iteratedDeriv (hf i hi) r).differentiable (by simp) x
    have hsum : (fun y => ∑ i ∈ s, iteratedDeriv r (f i) y) = ∑ i ∈ s, iteratedDeriv r (f i) := by
      funext y
      simp
    rw [hsum, deriv_sum hdiff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_succ]

theorem eventuallyEq_iteratedDeriv {f g : ℝ → ℝ} {x : ℝ} (r : ℕ)
    (h : f =ᶠ[nhds x] g) : iteratedDeriv r f x = iteratedDeriv r g x := by
  induction r generalizing x with
  | zero =>
    simpa [iteratedDeriv_zero] using h.eq_of_nhds
  | succ r ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv r f =ᶠ[nhds x] iteratedDeriv r g := by
      filter_upwards [h.eventually_nhds] with y hy
      exact ih hy
    exact hev.deriv_eq

/-- For `(r^2 - 1)^k`, all derivatives of order `< k` vanish at `r = 1`, and the `k`-th
derivative at `r = 1` equals `2^k * k!`. -/
theorem iteratedDeriv_sq_sub_one_pow_at (k j : ℕ) (hjk : j ≤ k) :
    iteratedDeriv j (fun r : ℝ => (r ^ 2 - 1) ^ k) 1 =
      if j = k then (2 : ℝ) ^ k * (k.factorial : ℝ) else 0 := by
  have hexpand : (fun r : ℝ => (r ^ 2 - 1) ^ k) =
      fun r => ∑ i ∈ Finset.range (k + 1),
        ((k.choose i : ℝ) * (2 : ℝ) ^ (k - i)) * (r - 1) ^ (k + i) := by
    funext r
    have hsq : r ^ 2 - 1 = (r - 1) ^ 2 + 2 * (r - 1) := by ring
    rw [hsq, add_pow]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : ((r - 1) ^ 2) ^ i * (2 * (r - 1)) ^ (k - i) =
        (2 : ℝ) ^ (k - i) * (r - 1) ^ (k + i) := by
      rw [mul_pow, ← pow_mul]
      calc (r - 1) ^ (2 * i) * (2 ^ (k - i) * (r - 1) ^ (k - i))
          = 2 ^ (k - i) * ((r - 1) ^ (2 * i) * (r - 1) ^ (k - i)) := by ring
        _ = 2 ^ (k - i) * (r - 1) ^ (2 * i + (k - i)) := by rw [← pow_add]
        _ = 2 ^ (k - i) * (r - 1) ^ (k + i) := by
            congr 2
            omega
    rw [hpow]
    ring
  rw [hexpand]
  have hsmooth : ∀ i ∈ Finset.range (k + 1),
      ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => ((k.choose i : ℝ) * (2 : ℝ) ^ (k - i)) * (r - 1) ^ (k + i)) := by
    intro i _
    exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow (k + i))
  rw [iteratedDeriv_sum_smooth _ _ hsmooth]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      iteratedDeriv j (fun r : ℝ => ((k.choose i : ℝ) * (2 : ℝ) ^ (k - i)) * (r - 1) ^ (k + i)) 1 =
        if j = k ∧ i = 0 then (2 : ℝ) ^ k * (k.factorial : ℝ) else 0 := by
    intro i _
    rw [iteratedDeriv_const_mul_field]
    dsimp only
    rw [iteratedDeriv_sub_pow_at]
    by_cases hcond : j = k ∧ i = 0
    · rcases hcond with ⟨rfl, rfl⟩
      simp
    · rw [if_neg hcond]
      have hne : j ≠ k + i := by omega
      rw [if_neg hne, mul_zero]
  dsimp only
  rw [Finset.sum_congr rfl hterm]
  by_cases heq : j = k
  · subst heq
    simp only [true_and, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte]
  · simp [heq]

/-- Recursive radial derivative operator on `ℝ^d \ {0}`:
`radialDerivOp 0 ψ = ψ` and `radialDerivOp (k + 1) ψ x = fderiv ℝ (radialDerivOp k ψ) x (‖x‖⁻¹ • x)`. -/
noncomputable def radialDerivOp {d : ℕ} :
    ℕ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)
  | 0, ψ => ψ
  | k + 1, ψ => fun x => fderiv ℝ (radialDerivOp k ψ) x (‖x‖⁻¹ • x)

theorem contDiffOn_unitDir {d : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖⁻¹ • x) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  have hne : x ≠ 0 := hx
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) norm x := contDiffAt_norm ℝ hne
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖⁻¹) x :=
    hnorm.inv (norm_ne_zero_iff.mpr hne)
  exact (hinv.smul contDiffAt_id).contDiffWithinAt

theorem contDiffOn_radialDerivOp {d : ℕ} (k : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialDerivOp k ψ) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
  induction k with
  | zero => exact hψ
  | succ k ih =>
    have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := isClosed_singleton.isOpen_compl
    have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (radialDerivOp k ψ))
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
      ih.fderiv_of_isOpen hopen (by simp)
    exact hfd.clm_apply contDiffOn_unitDir

theorem radialDerivOp_ray {d : ℕ} (k : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))))
    (ω : Sphere d) :
    ∀ r : ℝ, 0 < r →
      radialDerivOp k ψ (r • (ω : EuclideanSpace ℝ (Fin d))) =
        iteratedDeriv k (fun s : ℝ => ψ (s • (ω : EuclideanSpace ℝ (Fin d)))) r := by
  have hω_norm : ‖(ω : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    have hm := ω.2
    rwa [Metric.mem_sphere, dist_zero_right] at hm
  have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := isClosed_singleton.isOpen_compl
  induction k with
  | zero =>
    intro r _
    simp [radialDerivOp, iteratedDeriv_zero]
  | succ k ih =>
    intro r hr
    rw [iteratedDeriv_succ]
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (radialDerivOp k ψ)
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
      contDiffOn_radialDerivOp k ψ hψ
    have hne : r • (ω : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
      rw [smul_ne_zero_iff]
      refine ⟨ne_of_gt hr, ?_⟩
      intro h0
      rw [h0, norm_zero] at hω_norm
      exact zero_ne_one hω_norm
    have hdiff : DifferentiableAt ℝ (radialDerivOp k ψ) (r • (ω : EuclideanSpace ℝ (Fin d))) :=
      (hcd.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hne)
    have hray : HasDerivAt (fun s : ℝ => s • (ω : EuclideanSpace ℝ (Fin d)))
        (ω : EuclideanSpace ℝ (Fin d)) r := by
      simpa using (hasDerivAt_id r).smul_const (ω : EuclideanSpace ℝ (Fin d))
    have hcomp : HasDerivAt (fun s : ℝ => radialDerivOp k ψ (s • (ω : EuclideanSpace ℝ (Fin d))))
        (fderiv ℝ (radialDerivOp k ψ) (r • (ω : EuclideanSpace ℝ (Fin d)))
          (ω : EuclideanSpace ℝ (Fin d))) r :=
      hdiff.hasFDerivAt.comp_hasDerivAt r hray
    have hev : (fun s : ℝ => radialDerivOp k ψ (s • (ω : EuclideanSpace ℝ (Fin d)))) =ᶠ[nhds r]
        iteratedDeriv k (fun s : ℝ => ψ (s • (ω : EuclideanSpace ℝ (Fin d)))) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact ih s hs
    have hderiv_eq : deriv (iteratedDeriv k (fun s : ℝ => ψ (s • (ω : EuclideanSpace ℝ (Fin d))))) r =
        fderiv ℝ (radialDerivOp k ψ) (r • (ω : EuclideanSpace ℝ (Fin d)))
          (ω : EuclideanSpace ℝ (Fin d)) := by
      rw [← hev.deriv_eq, hcomp.deriv]
    rw [hderiv_eq]
    change fderiv ℝ (radialDerivOp k ψ) (r • (ω : EuclideanSpace ℝ (Fin d)))
        (‖r • (ω : EuclideanSpace ℝ (Fin d))‖⁻¹ • (r • (ω : EuclideanSpace ℝ (Fin d)))) =
      fderiv ℝ (radialDerivOp k ψ) (r • (ω : EuclideanSpace ℝ (Fin d)))
        (ω : EuclideanSpace ℝ (Fin d))
    congr 1
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), hω_norm, mul_one, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hr), one_smul]

theorem isSmoothOnSphere_radialDeriv {d : ℕ} (k : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) :
    IsSmoothOnSphere (radialDerivOnSphere k ψ) := by
  unfold IsSmoothOnSphere
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin d) => radialDerivOp k ψ (‖x‖⁻¹ • x))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    refine (contDiffOn_radialDerivOp k ψ hψ).comp contDiffOn_unitDir ?_
    intro x hx
    have hne : x ≠ 0 := hx
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hne)) hne
  refine hcomp.congr fun x hx => ?_
  have hne : x ≠ 0 := hx
  unfold radialExt
  rw [dif_neg hne]
  unfold radialDerivOnSphere
  have hray := radialDerivOp_ray k ψ hψ
    ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)⟩ 1 zero_lt_one
  simpa using hray.symm

end OMA.P_mo_483823

theorem OMA.solution : type_of% @OMA.S_mo_483823.main := by
  intro d n U
  constructor
  · intro hT
    -- Downward induction on `m` from `n` down to `1`: show `U k g = 0` for `k ≥ n + 1 - m`
    have hdown : ∀ (m : ℕ), ∀ (k : Fin (n + 1)),
        0 < k.1 → n + 1 - m ≤ k.1 → ∀ g : Sphere d → ℝ, IsSmoothOnSphere g → U k g = 0 := by
      intro m
      induction m with
      | zero =>
        intro k _ hk
        omega
      | succ m ih =>
        intro k hkpos hkge g hg
        by_cases hgt : n + 1 - m ≤ k.1
        · exact ih k hkpos hgt g hg
        · have hkeq : k.1 = n - m := by omega
          -- Test on φ(x) = (‖x‖^2 - 1)^(k - 1) * radialExt g x
          let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
            fun x => (‖x‖ ^ 2 - 1) ^ (k.1 - 1) * radialExt g x
          have hnorm_sq : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) := by
            have heq : (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) =
                fun x => @inner ℝ _ _ x x := funext fun x => (real_inner_self_eq_norm_sq x).symm
            rw [heq]
            exact contDiff_id.inner ℝ contDiff_id
          have hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
            ((hnorm_sq.sub contDiff_const).pow (k.1 - 1)).contDiffOn.mul hg
          have hsum := hT φ hφ_smooth
          have hprod_eq : (fun x : EuclideanSpace ℝ (Fin d) => (‖x‖ ^ 2 - 1) * φ x) =
              fun x => (‖x‖ ^ 2 - 1) ^ k.1 * radialExt g x := by
            funext x
            simp only [φ]
            have hpow : (‖x‖ ^ 2 - 1) * (‖x‖ ^ 2 - 1) ^ (k.1 - 1) = (‖x‖ ^ 2 - 1) ^ k.1 := by
              rw [← pow_succ']
              congr 1
              omega
            rw [← mul_assoc, hpow]
          rw [hprod_eq] at hsum
          -- Compute each summand j : Fin (n + 1)
          have hrad : ∀ (j : Fin (n + 1)),
              radialDerivOnSphere j.1 (fun x => (‖x‖ ^ 2 - 1) ^ k.1 * radialExt g x) =
                (iteratedDeriv j.1 (fun r : ℝ => (r ^ 2 - 1) ^ k.1) 1) • g := by
            intro j
            funext ω
            unfold radialDerivOnSphere
            have hω_norm : ‖(ω : EuclideanSpace ℝ (Fin d))‖ = 1 := by
              have hm := ω.2
              rwa [Metric.mem_sphere, dist_zero_right] at hm
            have hω_ne : (ω : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
              intro h0
              rw [h0, norm_zero] at hω_norm
              exact zero_ne_one hω_norm
            have hev : (fun r : ℝ => (‖r • (ω : EuclideanSpace ℝ (Fin d))‖ ^ 2 - 1) ^ k.1 *
                radialExt g (r • (ω : EuclideanSpace ℝ (Fin d)))) =ᶠ[nhds (1 : ℝ)]
                fun r : ℝ => (r ^ 2 - 1) ^ k.1 * g ω := by
              filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
              have hne_r : r • (ω : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
                smul_ne_zero (ne_of_gt hr) hω_ne
              have hnorm_r : ‖r • (ω : EuclideanSpace ℝ (Fin d))‖ = r := by
                rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), hω_norm, mul_one]
              have hrext : radialExt g (r • (ω : EuclideanSpace ℝ (Fin d))) = g ω := by
                unfold radialExt
                rw [dif_neg hne_r]
                congr 1
                apply Subtype.ext
                change ‖r • (ω : EuclideanSpace ℝ (Fin d))‖⁻¹ • (r • (ω : EuclideanSpace ℝ (Fin d))) =
                  (ω : EuclideanSpace ℝ (Fin d))
                rw [hnorm_r, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
              rw [hnorm_r, hrext]
            have hiteq : iteratedDeriv j.1
                (fun r : ℝ => (‖r • (ω : EuclideanSpace ℝ (Fin d))‖ ^ 2 - 1) ^ k.1 *
                  radialExt g (r • (ω : EuclideanSpace ℝ (Fin d)))) 1 =
                iteratedDeriv j.1 (fun r : ℝ => (r ^ 2 - 1) ^ k.1 * g ω) 1 :=
              OMA.P_mo_483823.eventuallyEq_iteratedDeriv j.1 hev
            rw [hiteq, OMA.P_mo_483823.iteratedDeriv_mul_const_field]
            rfl
          have hterm : ∀ j : Fin (n + 1),
              U j (radialDerivOnSphere j.1 (fun x => (‖x‖ ^ 2 - 1) ^ k.1 * radialExt g x)) =
                if j = k then ((2 : ℝ) ^ k.1 * (k.1.factorial : ℝ)) * U k g else 0 := by
            intro j
            rw [hrad j, map_smul, smul_eq_mul]
            by_cases hjk : j = k
            · subst hjk
              rw [if_pos rfl, OMA.P_mo_483823.iteratedDeriv_sq_sub_one_pow_at j.1 j.1 le_rfl,
                if_pos rfl]
            · rw [if_neg hjk]
              by_cases hlt : j.1 < k.1
              · rw [OMA.P_mo_483823.iteratedDeriv_sq_sub_one_pow_at k.1 j.1 (le_of_lt hlt),
                  if_neg (ne_of_lt hlt), zero_mul]
              · have hjgt : n + 1 - m ≤ j.1 := by
                  have hne_val : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
                  omega
                have hjpos : 0 < j.1 := by omega
                rw [ih j hjpos hjgt g hg, mul_zero]
          rw [Finset.sum_congr rfl fun j _ => hterm j] at hsum
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
          have hcoeff_ne : (2 : ℝ) ^ k.1 * (k.1.factorial : ℝ) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          exact (mul_eq_zero.mp hsum).resolve_left hcoeff_ne
    intro k hkpos g hg
    exact hdown (n + 1) k hkpos (by omega) g hg
  · intro hvan φ hφ
    have hnorm_sq : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) =
          fun x => @inner ℝ _ _ x x := funext fun x => (real_inner_self_eq_norm_sq x).symm
      rw [heq]
      exact contDiff_id.inner ℝ contDiff_id
    have hψ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (‖x‖ ^ 2 - 1) * φ x)
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
      (hnorm_sq.sub contDiff_const).contDiffOn.mul hφ
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk0 : k.1 = 0
    · have hzero : radialDerivOnSphere k.1 (fun x => (‖x‖ ^ 2 - 1) * φ x) = 0 := by
        funext ω
        unfold radialDerivOnSphere
        rw [hk0, iteratedDeriv_zero]
        have hω_norm : ‖(ω : EuclideanSpace ℝ (Fin d))‖ = 1 := by
          have hm := ω.2
          rwa [Metric.mem_sphere, dist_zero_right] at hm
        simp [hω_norm]
      rw [hzero, map_zero]
    · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      exact hvan k hkpos _ (OMA.P_mo_483823.isSmoothOnSphere_radialDeriv k.1 _ hψ)
