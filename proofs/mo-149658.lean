import OMAStatements.S_mo_149658
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Factorial.Basic

open OMA.S_mo_149658

namespace OMA.P_mo_149658

theorem partialX_mul_t {m : ℕ} (i : Fin m) (φ : ℝ → ℝ) (u : (Fin m → ℝ) × ℝ → ℝ) :
    partialX i (fun q => φ q.2 * u q) = fun q => φ q.2 * partialX i u q := by
  funext ⟨x, t⟩
  change deriv (fun s => φ t * u (Function.update x i s, t)) (x i) =
    φ t * deriv (fun s => u (Function.update x i s, t)) (x i)
  exact deriv_const_mul_field (φ t)

theorem partialX_iter_mul_t {m : ℕ} (i : Fin m) (k : ℕ) (φ : ℝ → ℝ)
    (u : (Fin m → ℝ) × ℝ → ℝ) :
    (partialX i)^[k] (fun q => φ q.2 * u q) = fun q => φ q.2 * (partialX i)^[k] u q := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [partialX_mul_t, ih]

theorem foldr_partialX_mul_t {m : ℕ} (L : List (Fin m)) (α : Fin m → ℕ) (φ : ℝ → ℝ)
    (u : (Fin m → ℝ) × ℝ → ℝ) :
    L.foldr (fun i acc => (partialX i)^[α i] acc) (fun q => φ q.2 * u q) =
      fun q => φ q.2 * L.foldr (fun i acc => (partialX i)^[α i] acc) u q := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons]
    rw [ih, partialX_iter_mul_t]

theorem partialXMulti_mul_t {m : ℕ} (α : Fin m → ℕ) (φ : ℝ → ℝ)
    (u : (Fin m → ℝ) × ℝ → ℝ) :
    partialXMulti α (fun q => φ q.2 * u q) = fun q => φ q.2 * partialXMulti α u q :=
  foldr_partialX_mul_t (List.finRange m) α φ u

/-- A separable product function `(x, t) ↦ g t * ∏ j, h j (x j)`. -/
def sepFun {m : ℕ} (g : ℝ → ℝ) (h : Fin m → ℝ → ℝ) : (Fin m → ℝ) × ℝ → ℝ :=
  fun p => g p.2 * ∏ j : Fin m, h j (p.1 j)

theorem partialT_sepFun {m : ℕ} (g : ℝ → ℝ) (h : Fin m → ℝ → ℝ) :
    partialT (sepFun g h) = sepFun (deriv g) h := by
  funext ⟨x, t⟩
  change deriv (fun s => g s * ∏ j : Fin m, h j (x j)) t =
    deriv g t * ∏ j : Fin m, h j (x j)
  exact deriv_mul_const_field (∏ j : Fin m, h j (x j))

theorem partialT_iter_sepFun {m : ℕ} (l : ℕ) (g : ℝ → ℝ) (h : Fin m → ℝ → ℝ) :
    partialT^[l] (sepFun g h) = sepFun (iteratedDeriv l g) h := by
  induction l generalizing g with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ l ih =>
    rw [Function.iterate_succ_apply, partialT_sepFun, ih, iteratedDeriv_succ']

theorem partialX_sepFun {m : ℕ} (i : Fin m) (g : ℝ → ℝ) (h : Fin m → ℝ → ℝ) :
    partialX i (sepFun g h) = sepFun g (Function.update h i (deriv (h i))) := by
  funext ⟨x, t⟩
  change deriv (fun s => g t * ∏ j : Fin m, h j (Function.update x i s j)) (x i) =
    g t * ∏ j : Fin m, Function.update h i (deriv (h i)) j (x j)
  have hprod : ∀ s : ℝ,
      g t * ∏ j : Fin m, h j (Function.update x i s j) =
        (g t * ∏ j ∈ Finset.univ.erase i, h j (x j)) * h i s := by
    intro s
    rw [← Finset.mul_prod_erase Finset.univ (fun j => h j (Function.update x i s j))
      (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hrest : ∏ j ∈ Finset.univ.erase i, h j (Function.update x i s j) =
        ∏ j ∈ Finset.univ.erase i, h j (x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    ring
  have hfn : (fun s => g t * ∏ j : Fin m, h j (Function.update x i s j)) =
      fun s => (g t * ∏ j ∈ Finset.univ.erase i, h j (x j)) * h i s :=
    funext hprod
  rw [hfn, deriv_const_mul_field]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => Function.update h i (deriv (h i)) j (x j))
    (Finset.mem_univ i)]
  simp only [Function.update_self]
  have hrest2 : ∏ j ∈ Finset.univ.erase i, Function.update h i (deriv (h i)) j (x j) =
      ∏ j ∈ Finset.univ.erase i, h j (x j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest2]
  ring

theorem partialX_iter_sepFun {m : ℕ} (i : Fin m) (k : ℕ) (g : ℝ → ℝ) (h : Fin m → ℝ → ℝ) :
    (partialX i)^[k] (sepFun g h) = sepFun g (Function.update h i (iteratedDeriv k (h i))) := by
  induction k generalizing h with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, partialX_sepFun, ih]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [iteratedDeriv_succ']
    · simp [hj]

theorem foldr_partialX_sepFun {m : ℕ} (L : List (Fin m)) (hL : L.Nodup) (α : Fin m → ℕ)
    (g : ℝ → ℝ) (h : Fin m → ℝ → ℝ) :
    L.foldr (fun i acc => (partialX i)^[α i] acc) (sepFun g h) =
      sepFun g (fun j => if j ∈ L then iteratedDeriv (α j) (h j) else h j) := by
  induction L with
  | nil =>
    simp
  | cons i L ih =>
    rcases List.nodup_cons.mp hL with ⟨hiL, hL'⟩
    simp only [List.foldr_cons]
    rw [ih hL', partialX_iter_sepFun]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hiL]
    · simp [hj]

theorem partialMulti_sepFun {m : ℕ} (α : Fin m → ℕ) (l : ℕ)
    (g : ℝ → ℝ) (h : Fin m → ℝ → ℝ) (x : Fin m → ℝ) (t : ℝ) :
    partialMulti α l (sepFun g h) (x, t) =
      iteratedDeriv l g t * ∏ j : Fin m, iteratedDeriv (α j) (h j) (x j) := by
  unfold partialMulti partialXMulti
  rw [partialT_iter_sepFun, foldr_partialX_sepFun (List.finRange m) (List.nodup_finRange m)]
  simp [sepFun]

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

end OMA.P_mo_149658

theorem OMA.solution : type_of% @OMA.S_mo_149658.main := by
  intro m S c
  constructor
  · intro hcomm idx hidx hl ⟨x₀, t₀⟩
    rcases idx with ⟨α, l⟩
    dsimp only at hl
    let φ : ℝ → ℝ := fun t => (t - t₀) ^ l
    let u : (Fin m → ℝ) × ℝ → ℝ := fun p => ∏ j : Fin m, (p.1 j - x₀ j) ^ (α j)
    have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
      (contDiff_id.sub contDiff_const).pow l
    have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := by
      have hfin : ∀ s : Finset (Fin m),
          ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin m → ℝ) × ℝ => ∏ j ∈ s, (p.1 j - x₀ j) ^ (α j)) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simpa using (contDiff_const (c := (1 : ℝ)))
        | @insert j s' hj ih =>
          have hfac : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin m → ℝ) × ℝ => (p.1 j - x₀ j) ^ (α j)) :=
            (((contDiff_apply ℝ ℝ j).comp contDiff_fst).sub contDiff_const).pow (α j)
          have heq_p : (fun p : (Fin m → ℝ) × ℝ => ∏ k ∈ insert j s', (p.1 k - x₀ k) ^ (α k)) =
              fun p => (p.1 j - x₀ j) ^ (α j) * ∏ k ∈ s', (p.1 k - x₀ k) ^ (α k) := by
            funext p
            exact Finset.prod_insert hj
          rw [heq_p]
          exact hfac.mul ih
      exact hfin Finset.univ
    have heq := hcomm φ u hφ_smooth hu_smooth (x₀, t₀)
    have hφ0 : φ t₀ = 0 := by
      simp [φ, zero_pow (Nat.ne_of_gt hl)]
    rw [hφ0, zero_mul] at heq
    have hsep : (fun q : (Fin m → ℝ) × ℝ => φ q.2 * u q) =
        OMA.P_mo_149658.sepFun φ (fun j s => (s - x₀ j) ^ (α j)) := rfl
    rw [hsep] at heq
    unfold applyDiffOp at heq
    have hterm : ∀ idx' ∈ S,
        c idx' (x₀, t₀) * partialMulti idx'.1 idx'.2
            (OMA.P_mo_149658.sepFun φ (fun j s => (s - x₀ j) ^ (α j))) (x₀, t₀) =
          if idx' = (α, l) then
            c (α, l) (x₀, t₀) * ((l.factorial : ℝ) * ∏ j : Fin m, ((α j).factorial : ℝ))
          else 0 := by
      intro ⟨β, r⟩ _
      rw [OMA.P_mo_149658.partialMulti_sepFun, OMA.P_mo_149658.iteratedDeriv_sub_pow_at]
      by_cases hrl : r = l
      · subst hrl
        by_cases hβα : β = α
        · subst hβα
          simp [OMA.P_mo_149658.iteratedDeriv_sub_pow_at]
        · have hne_idx : (β, r) ≠ (α, r) := fun h => hβα (Prod.mk.inj h).1
          rw [if_neg hne_idx, if_pos rfl]
          have hex : ∃ j : Fin m, β j ≠ α j := by
            by_contra hall
            push Not at hall
            exact hβα (funext hall)
          rcases hex with ⟨j₀, hj₀⟩
          have hprod0 : ∏ j : Fin m, iteratedDeriv (β j) (fun s => (s - x₀ j) ^ (α j)) (x₀ j) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            rw [OMA.P_mo_149658.iteratedDeriv_sub_pow_at, if_neg hj₀]
          rw [hprod0, mul_zero, mul_zero]
      · have hne_idx : (β, r) ≠ (α, l) := fun h => hrl (Prod.mk.inj h).2
        rw [if_neg hne_idx, if_neg hrl, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S (α, l), if_pos hidx] at heq
    have hfac_ne : (l.factorial : ℝ) * ∏ j : Fin m, ((α j).factorial : ℝ) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)) ?_
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α j))
    exact (mul_eq_zero.mp heq).resolve_right hfac_ne
  · intro hvan φ u _ _ p
    unfold applyDiffOp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx hidx => ?_
    rcases idx with ⟨α, l⟩
    cases l with
    | zero =>
      unfold partialMulti
      simp only [Function.iterate_zero, id_eq]
      rw [OMA.P_mo_149658.partialXMulti_mul_t]
      ring
    | succ l' =>
      have hc0 : c (α, l' + 1) p = 0 := hvan (α, l' + 1) hidx (Nat.succ_pos l') p
      rw [hc0]
      ring
