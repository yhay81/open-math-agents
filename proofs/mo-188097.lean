import OMAStatements.S_mo_188097
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_188097

private lemma rpow_second_deriv {e y : ℝ} (hy : 0 < y) :
    -(y ^ 2) * deriv (fun t => deriv (fun u => u ^ e) t) y = e * (1 - e) * y ^ e := by
  have hd1 : (fun t => deriv (fun u => u ^ e) t) =ᶠ[nhds y] (fun t => e * t ^ (e - 1)) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).deriv
  have hd2 : HasDerivAt (fun t => e * t ^ (e - 1)) (e * ((e - 1) * y ^ (e - 1 - 1))) y :=
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))).const_mul e
  rw [hd1.deriv_eq, hd2.deriv]
  have hpow : y ^ 2 * y ^ (e - 1 - 1) = y ^ e := by
    have h2 : y ^ 2 = y ^ (2 : ℝ) := (Real.rpow_two y).symm
    rw [h2, ← Real.rpow_add hy]
    congr 1
    ring
  calc
    -(y ^ 2) * (e * ((e - 1) * y ^ (e - 1 - 1)))
        = e * (1 - e) * (y ^ 2 * y ^ (e - 1 - 1)) := by ring
    _ = e * (1 - e) * y ^ e := by rw [hpow]

private lemma linear_indep_aux :
    ∀ (g : ℕ) (s : Fin g → ℝ) (w : Fin g → ℤ),
      (∀ j : Fin g, s j - (w j : ℝ) / 2 ≠ 1 / 2) →
      ∀ c : (Fin g → Bool) → ℝ,
        (∀ y : Fin g → ℝ, (∀ i : Fin g, 0 < y i) →
          ∑ b : Fin g → Bool, c b * eigenFn s w b y = 0) →
        ∀ b : Fin g → Bool, c b = 0 := by
  intro g
  induction g with
  | zero =>
    intro s w _ c hc b
    have h0 := hc Fin.elim0 (fun i => Fin.elim0 i)
    have huniq : ∀ b' : Fin 0 → Bool, b' = b := fun b' => funext fun i => Fin.elim0 i
    have hsum : ∑ b' : Fin 0 → Bool, c b' * eigenFn s w b' Fin.elim0 = c b := by
      have : (Finset.univ : Finset (Fin 0 → Bool)) = {b} := by
        ext b'
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact huniq b'
      rw [this, Finset.sum_singleton]
      simp [eigenFn]
    linarith
  | succ g ih =>
    intro s w hne c hc
    let s' : Fin g → ℝ := fun j => s j.succ
    let w' : Fin g → ℤ := fun j => w j.succ
    have hne' : ∀ j : Fin g, s' j - (w' j : ℝ) / 2 ≠ 1 / 2 := fun j => hne j.succ
    let cT : (Fin g → Bool) → ℝ := fun b' => c (Fin.cons true b')
    let cF : (Fin g → Bool) → ℝ := fun b' => c (Fin.cons false b')
    set μ₀ : ℝ := s 0 - (w 0 : ℝ) / 2
    -- Split sum over Fin (g + 1) → Bool into b 0 = true and b 0 = false
    have hsplit : ∀ (t : ℝ) (y' : Fin g → ℝ),
        ∑ b : Fin (g + 1) → Bool, c b * eigenFn s w b (Fin.cons t y') =
          t ^ μ₀ * (∑ b' : Fin g → Bool, cT b' * eigenFn s' w' b' y') +
          t ^ (1 - μ₀) * (∑ b' : Fin g → Bool, cF b' * eigenFn s' w' b' y') := by
      intro t y'
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (g + 1) → Bool))
        (fun b => b 0 = true)]
      have hT : ∑ b ∈ Finset.univ.filter (fun b : Fin (g + 1) → Bool => b 0 = true),
          c b * eigenFn s w b (Fin.cons t y') =
          t ^ μ₀ * ∑ b' : Fin g → Bool, cT b' * eigenFn s' w' b' y' := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun b => fun j : Fin g => b j.succ)
          (fun b' => Fin.cons true b') ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro b' _; simp
        · intro b hb
          have hb0 : b 0 = true := (Finset.mem_filter.mp hb).2
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [hb0]
          · intro j; simp
        · intro b' _
          funext j; simp
        · intro b hb
          have hb0 : b 0 = true := (Finset.mem_filter.mp hb).2
          have hcons : Fin.cons true (fun j : Fin g => b j.succ) = b := by
            funext i
            refine Fin.cases ?_ ?_ i
            · simp [hb0]
            · intro j; simp
          simp only [cT, hcons, eigenFn, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have he0 : eigenExp s w b 0 = μ₀ := by simp [eigenExp, hb0, μ₀]
          have hej : ∀ j : Fin g, eigenExp s w b j.succ = eigenExp s' w' (fun k => b k.succ) j :=
            fun j => by simp [eigenExp, s', w']
          simp only [he0, hej]
          ring
      have hF : ∑ b ∈ Finset.univ.filter (fun b : Fin (g + 1) → Bool => ¬ b 0 = true),
          c b * eigenFn s w b (Fin.cons t y') =
          t ^ (1 - μ₀) * ∑ b' : Fin g → Bool, cF b' * eigenFn s' w' b' y' := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun b => fun j : Fin g => b j.succ)
          (fun b' => Fin.cons false b') ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro b' _; simp
        · intro b hb
          have hb0 : b 0 = false := by
            have := (Finset.mem_filter.mp hb).2
            cases h : b 0 <;> simp_all
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [hb0]
          · intro j; simp
        · intro b' _
          funext j; simp
        · intro b hb
          have hb0 : b 0 = false := by
            have := (Finset.mem_filter.mp hb).2
            cases h : b 0 <;> simp_all
          have hcons : Fin.cons false (fun j : Fin g => b j.succ) = b := by
            funext i
            refine Fin.cases ?_ ?_ i
            · simp [hb0]
            · intro j; simp
          simp only [cF, hcons, eigenFn, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have he0 : eigenExp s w b 0 = 1 - μ₀ := by simp [eigenExp, hb0, μ₀]
          have hej : ∀ j : Fin g, eigenExp s w b j.succ = eigenExp s' w' (fun k => b k.succ) j :=
            fun j => by simp [eigenExp, s', w']
          simp only [he0, hej]
          ring
      rw [hT, hF]
    have h2ne : (2 : ℝ) ^ μ₀ ≠ (2 : ℝ) ^ (1 - μ₀) := by
      intro heq
      have hμ : μ₀ = 1 - μ₀ := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp heq
      have h0 := hne 0
      dsimp [μ₀] at hμ
      exact h0 (by linarith)
    have hcT0 : ∀ y' : Fin g → ℝ, (∀ i : Fin g, 0 < y' i) →
        ∑ b' : Fin g → Bool, cT b' * eigenFn s' w' b' y' = 0 := by
      intro y' hy'
      have h1 := hc (Fin.cons 1 y') (Fin.cases (by norm_num) hy')
      have h2 := hc (Fin.cons 2 y') (Fin.cases (by norm_num) hy')
      rw [hsplit 1 y', Real.one_rpow, Real.one_rpow, one_mul, one_mul] at h1
      rw [hsplit 2 y'] at h2
      set A := ∑ b' : Fin g → Bool, cT b' * eigenFn s' w' b' y'
      set B := ∑ b' : Fin g → Bool, cF b' * eigenFn s' w' b' y'
      have hB : B = -A := by linarith
      rw [hB] at h2
      have hfac : ((2 : ℝ) ^ μ₀ - (2 : ℝ) ^ (1 - μ₀)) * A = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h2ne)
    have hcF0 : ∀ y' : Fin g → ℝ, (∀ i : Fin g, 0 < y' i) →
        ∑ b' : Fin g → Bool, cF b' * eigenFn s' w' b' y' = 0 := by
      intro y' hy'
      have h1 := hc (Fin.cons 1 y') (Fin.cases (by norm_num) hy')
      rw [hsplit 1 y', Real.one_rpow, Real.one_rpow, one_mul, one_mul, hcT0 y' hy', zero_add] at h1
      exact h1
    have ihT := ih s' w' hne' cT hcT0
    have ihF := ih s' w' hne' cF hcF0
    intro b
    have hcons : b = Fin.cons (b 0) (fun j : Fin g => b j.succ) := by
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    rw [hcons]
    cases hb0 : b 0
    · exact ihF (fun j => b j.succ)
    · exact ihT (fun j => b j.succ)

theorem OMA.solution : type_of% @OMA.S_mo_188097.main := by
  intro g s w hne
  constructor
  · intro b j y hy
    set e := eigenExp s w b j
    set C := ∏ i ∈ Finset.univ.erase j, (y i) ^ (eigenExp s w b i)
    have hfn : ∀ u : ℝ, eigenFn s w b (Function.update y j u) = C * u ^ e := by
      intro u
      unfold eigenFn
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      have hrest : ∏ i ∈ Finset.univ.erase j,
          (Function.update y j u i) ^ (eigenExp s w b i) = C := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest, mul_comm]
    have hfn_eq : (fun u => eigenFn s w b (Function.update y j u)) = fun u => C * u ^ e :=
      funext hfn
    rw [hfn_eq]
    have hd1 : (fun t => deriv (fun u => C * u ^ e) t) = fun t => C * deriv (fun u => u ^ e) t := by
      ext t
      exact deriv_const_mul_field C
    rw [hd1, deriv_const_mul_field C]
    have h1 := rpow_second_deriv (e := e) (hy j)
    have heig : e * (1 - e) = (s j - (w j : ℝ) / 2) * (1 - (s j - (w j : ℝ) / 2)) := by
      dsimp [e, eigenExp]
      cases b j
      · simp
        ring
      · simp
    have hfy : eigenFn s w b y = C * (y j) ^ e := by
      simpa [Function.update_eq_self] using hfn (y j)
    rw [hfy, ← heig]
    calc
      -(y j) ^ 2 * (C * deriv (fun t => deriv (fun u => u ^ e) t) (y j))
          = C * (-(y j ^ 2) * deriv (fun t => deriv (fun u => u ^ e) t) (y j)) := by ring
      _ = C * (e * (1 - e) * (y j) ^ e) := by rw [h1]
      _ = e * (1 - e) * (C * (y j) ^ e) := by ring
  · exact linear_indep_aux g s w hne
