import OMAStatements.S_mo_479463
import Mathlib

open OMA.S_mo_479463

private lemma curve_10 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (c : Fin (d + 1) → V) : curve c ((1, 0) : K × K) = c 0 := by
  simp only [curve]
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp
  · intro i _ hi
    have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [zero_pow this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma curve_01 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (c : Fin (d + 1) → V) : curve c ((0, 1) : K × K) = c (Fin.last d) := by
  simp only [curve]
  rw [Finset.sum_eq_single (Fin.last d)]
  · simp
  · intro i _ hi
    have : d - (i : ℕ) ≠ 0 := by
      have hlt : (i : ℕ) < d := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) fun h =>
        hi (Fin.ext h)
      omega
    simp [zero_pow this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma surf_s10 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d e : ℕ} (F : Fin (d + 1) → Fin (e + 1) → V) (s : K × K) :
    surf F s ((1, 0) : K × K) = curve (fun i => F i 0) s := by
  simp only [surf, curve_10]
  rfl

private lemma surf_s01 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d e : ℕ} (F : Fin (d + 1) → Fin (e + 1) → V) (s : K × K) :
    surf F s ((0, 1) : K × K) = curve (fun i => F i (Fin.last e)) s := by
  simp only [surf, curve_01]
  rfl

private lemma surf_10t {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d e : ℕ} (F : Fin (d + 1) → Fin (e + 1) → V) (t : K × K) :
    surf F ((1, 0) : K × K) t = curve (F 0) t := by
  change curve (fun i => curve (F i) t) ((1, 0) : K × K) = curve (F 0) t
  exact curve_10 _

private lemma surf_01t {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d e : ℕ} (F : Fin (d + 1) → Fin (e + 1) → V) (t : K × K) :
    surf F ((0, 1) : K × K) t = curve (F (Fin.last d)) t := by
  change curve (fun i => curve (F i) t) ((0, 1) : K × K) = curve (F (Fin.last d)) t
  exact curve_01 _

private lemma curve_eq_iff {K V : Type} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    {d : ℕ} (c c' : Fin (d + 1) → V) :
    (∀ s : K × K, curve c s = curve c' s) ↔ c = c' := by
  constructor
  · intro h
    let b := Module.Basis.ofVectorSpace K V
    funext i
    apply b.repr.injective
    ext j
    let p : Polynomial K := ∑ k : Fin (d + 1), Polynomial.C (b.repr (c k) j) * Polynomial.X ^ (k : ℕ)
    let p' : Polynomial K := ∑ k : Fin (d + 1), Polynomial.C (b.repr (c' k) j) * Polynomial.X ^ (k : ℕ)
    have hpeq : p = p' := by
      apply Polynomial.funext
      intro x
      have hx := congrArg (fun v => b.repr v j) (h (1, x))
      have hl : p.eval x = ∑ k : Fin (d + 1), b.repr (c k) j * x ^ (k : ℕ) := by
        simp [p, Polynomial.eval_finsetSum]
      have hr : p'.eval x = ∑ k : Fin (d + 1), b.repr (c' k) j * x ^ (k : ℕ) := by
        simp [p', Polynomial.eval_finsetSum]
      rw [hl, hr]
      simp only [curve, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_pow, one_mul] at hx
      simpa [mul_comm] using hx
    have hc := congrArg (fun q : Polynomial K => q.coeff (i : ℕ)) hpeq
    simp only [p, p', Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at hc
    · simpa using hc
    · intro k _ hk; simp [show (i : ℕ) ≠ (k : ℕ) from fun he => hk (Fin.ext he.symm)]
    · intro hi; exact absurd (Finset.mem_univ _) hi
    · intro k _ hk; simp [show (i : ℕ) ≠ (k : ℕ) from fun he => hk (Fin.ext he.symm)]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · rintro rfl; intro _; rfl

private lemma surf_eq_iff {K V : Type} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    {d e : ℕ} (F F' : Fin (d + 1) → Fin (e + 1) → V) :
    (∀ s t : K × K, surf F s t = surf F' s t) ↔ F = F' := by
  constructor
  · intro h
    have h1 : ∀ t : K × K, (fun i => curve (F i) t) = (fun i => curve (F' i) t) := fun t =>
      (curve_eq_iff _ _).mp fun s => h s t
    funext i
    exact (curve_eq_iff _ _).mp fun t => congrFun (h1 t) i
  · rintro rfl; intro _ _; rfl

private lemma sameBoundary_iff {K V : Type} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    {d e : ℕ} (F F' : Fin (d + 1) → Fin (e + 1) → V) :
    SameBoundary K F F' ↔
      (∀ i, F i 0 = F' i 0) ∧ (∀ i, F i (Fin.last e) = F' i (Fin.last e)) ∧
      (∀ j, F 0 j = F' 0 j) ∧ (∀ j, F (Fin.last d) j = F' (Fin.last d) j) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := (curve_eq_iff (fun i => F i 0) (fun i => F' i 0)).mp fun s => by
        simpa [surf_s10] using (h s).1
      exact congrFun this
    · have := (curve_eq_iff (fun i => F i (Fin.last e)) (fun i => F' i (Fin.last e))).mp fun s => by
        simpa [surf_s01] using (h s).2.1
      exact congrFun this
    · have := (curve_eq_iff (F 0) (F' 0)).mp fun t => by
        simpa [surf_10t] using (h t).2.2.1
      exact congrFun this
    · have := (curve_eq_iff (F (Fin.last d)) (F' (Fin.last d))).mp fun t => by
        simpa [surf_01t] using (h t).2.2.2
      exact congrFun this
  · rintro ⟨h1, h2, h3, h4⟩ s
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [surf_s10, surf_s10]; congr 1; funext i; exact h1 i
    · rw [surf_s01, surf_s01]; congr 1; funext i; exact h2 i
    · rw [surf_10t, surf_10t]; congr 1; funext j; exact h3 j
    · rw [surf_01t, surf_01t]; congr 1; funext j; exact h4 j

private def pad {V : Type} [Zero V] {d e : ℕ} (G : Fin (d + 1) → Fin (e + 1) → V)
    (i : Fin (d + 2 + 1)) (j : Fin (e + 2 + 1)) : V :=
  if h1 : 0 < (i : ℕ) ∧ (i : ℕ) < d + 2 then
    if h2 : 0 < (j : ℕ) ∧ (j : ℕ) < e + 2 then
      G ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
    else 0
  else 0

private lemma curve_pad {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (g : Fin (d + 1) → V) (s : K × K) :
    (s.1 * s.2) • curve g s =
      ∑ i : Fin (d + 2 + 1), (s.1 ^ (d + 2 - (i : ℕ)) * s.2 ^ (i : ℕ)) •
        (if h : 0 < (i : ℕ) ∧ (i : ℕ) < d + 2 then g ⟨i.1 - 1, by omega⟩ else 0) := by
  rw [curve, Finset.smul_sum]
  let f : Fin (d + 1) → Fin (d + 2 + 1) := fun k => ⟨k.1 + 1, by omega⟩
  have hfinj : Function.Injective f := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp [f] at this; exact this)
  have hsum :
      ∑ i : Fin (d + 2 + 1), (s.1 ^ (d + 2 - (i : ℕ)) * s.2 ^ (i : ℕ)) •
        (if h : 0 < (i : ℕ) ∧ (i : ℕ) < d + 2 then g ⟨i.1 - 1, by omega⟩ else 0) =
      ∑ k : Fin (d + 1), (s.1 ^ (d + 2 - (f k : ℕ)) * s.2 ^ (f k : ℕ)) •
        (if h : 0 < (f k : ℕ) ∧ (f k : ℕ) < d + 2 then g ⟨(f k).1 - 1, by omega⟩ else 0) := by
    have hsub_eq :
        ∑ i ∈ Finset.univ.image f, (s.1 ^ (d + 2 - (i : ℕ)) * s.2 ^ (i : ℕ)) •
          (if h : 0 < (i : ℕ) ∧ (i : ℕ) < d + 2 then g ⟨i.1 - 1, by omega⟩ else 0) =
        ∑ i : Fin (d + 2 + 1), (s.1 ^ (d + 2 - (i : ℕ)) * s.2 ^ (i : ℕ)) •
          (if h : 0 < (i : ℕ) ∧ (i : ℕ) < d + 2 then g ⟨i.1 - 1, by omega⟩ else 0) :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        have hnot : ¬ (0 < (i : ℕ) ∧ (i : ℕ) < d + 2) := fun hlt =>
          hi (Finset.mem_image.mpr ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [f]; omega)⟩)
        rw [dif_neg hnot, smul_zero]
    rw [← hsub_eq, Finset.sum_image (fun a _ b _ h => hfinj h)]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : 0 < (f k : ℕ) ∧ (f k : ℕ) < d + 2 := by
    constructor <;> dsimp [f] <;> omega
  rw [dif_pos hk, smul_smul]
  have hidx : (⟨(f k).1 - 1, by omega⟩ : Fin (d + 1)) = k := Fin.ext (by dsimp [f])
  rw [hidx]
  congr 1
  have hsub : d + 2 - (k.1 + 1) = (d - k.1) + 1 := by omega
  simp only [f, hsub, pow_succ]
  ring

private lemma surf_pad {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d e : ℕ} (G : Fin (d + 1) → Fin (e + 1) → V) (s t : K × K) :
    (s.1 * s.2 * (t.1 * t.2)) • surf G s t = surf (pad G) s t := by
  have h1 : (s.1 * s.2 * (t.1 * t.2)) • surf G s t =
      (s.1 * s.2) • curve (fun i => (t.1 * t.2) • curve (G i) t) s := by
    simp only [surf, curve, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring
  rw [h1, curve_pad]
  simp only [surf]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  by_cases hi : 0 < (i : ℕ) ∧ (i : ℕ) < d + 2
  · rw [dif_pos hi, curve_pad]
    simp only [curve]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [pad, dif_pos hi]
  · rw [dif_neg hi]
    simp only [curve]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [pad, dif_neg hi, smul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_479463.main := by
  intro K V _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1)
    intro d e hd he C₀ C₁ D₀ D₁ α β γ δ hL
    rcases hL.factors with ⟨hα, hβ, hγ, hδ⟩
    rcases hL.points with ⟨hp00, hp10, hp01, hp11⟩
    constructor
    · rintro ⟨F, a₀, a₁, b₀, b₁, ⟨ha₀, ha₁, hb₀, hb₁⟩, hC₀, hC₁, hD₀, hD₁⟩
      have e00 : b₀ = a₀ * α := by
        have h1 := hC₀ ((1, 0) : K × K)
        have h2 := hD₀ ((1, 0) : K × K)
        rw [surf_s10, curve_10, hL.p00, smul_smul] at h1
        rw [surf_10t, curve_10] at h2
        rw [h2] at h1
        have h3 : (b₀ - a₀ * α) • curve D₀ ((1, 0) : K × K) = 0 := by
          rw [sub_smul, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hp00)
      have e10 : b₁ = a₀ * β := by
        have h1 := hC₀ ((0, 1) : K × K)
        have h2 := hD₁ ((1, 0) : K × K)
        rw [surf_s10, curve_01, hL.p10, smul_smul] at h1
        rw [surf_01t, curve_10] at h2
        rw [h2] at h1
        have h3 : (b₁ - a₀ * β) • curve D₁ ((1, 0) : K × K) = 0 := by
          rw [sub_smul, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hp10)
      have e01 : b₀ = a₁ * γ := by
        have h1 := hC₁ ((1, 0) : K × K)
        have h2 := hD₀ ((0, 1) : K × K)
        rw [surf_s01, curve_10, hL.p01, smul_smul] at h1
        rw [surf_10t, curve_01] at h2
        rw [h2] at h1
        have h3 : (b₀ - a₁ * γ) • curve D₀ ((0, 1) : K × K) = 0 := by
          rw [sub_smul, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hp01)
      have e11 : b₁ = a₁ * δ := by
        have h1 := hC₁ ((0, 1) : K × K)
        have h2 := hD₁ ((0, 1) : K × K)
        rw [surf_s01, curve_01, hL.p11, smul_smul] at h1
        rw [surf_01t, curve_01] at h2
        rw [h2] at h1
        have h3 : (b₁ - a₁ * δ) • curve D₁ ((0, 1) : K × K) = 0 := by
          rw [sub_smul, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hp11)
      have hmul : (a₀ * a₁) * (α * δ) = (a₀ * a₁) * (β * γ) := by
        calc (a₀ * a₁) * (α * δ) = (a₀ * α) * (a₁ * δ) := by ring
          _ = b₀ * b₁ := by rw [← e00, ← e11]
          _ = (a₁ * γ) * (a₀ * β) := by rw [e01, e10]
          _ = (a₀ * a₁) * (β * γ) := by ring
      exact mul_left_cancel₀ (mul_ne_zero ha₀ ha₁) hmul
    · intro hhol
      let a₀ : K := 1
      let a₁ : K := α / γ
      let b₀ : K := α
      let b₁ : K := β
      have ha₁ : a₁ ≠ 0 := div_ne_zero hα hγ
      have hne_d : (0 : Fin (d + 1)) ≠ Fin.last d := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hne_e : (0 : Fin (e + 1)) ≠ Fin.last e := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      let F : Fin (d + 1) → Fin (e + 1) → V := fun i j =>
        if j = 0 then C₀ i
        else if j = Fin.last e then a₁ • C₁ i
        else if i = 0 then b₀ • D₀ j
        else if i = Fin.last d then b₁ • D₁ j
        else 0
      refine ⟨F, a₀, a₁, b₀, b₁, ⟨one_ne_zero, ha₁, hα, hβ⟩, ?_, ?_, ?_, ?_⟩
      · intro s; rw [surf_s10]; simp [F, a₀]
      · intro s; rw [surf_s01]
        simp only [curve, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [F]
        rw [if_neg hne_e.symm, if_pos rfl, smul_comm]
      · intro t; rw [surf_10t]
        simp only [curve, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_comm]
        congr 1
        by_cases hj0 : j = 0
        · subst hj0
          have := hL.p00
          simp only [curve_10] at this
          simp [F, b₀, this]
        · by_cases hje : j = Fin.last e
          · subst hje
            have := hL.p01
            simp only [curve_10, curve_01] at this
            simp only [F, hne_e.symm, ↓reduceIte, this, smul_smul, a₁, b₀]
            congr 1; field_simp [hγ]
          · simp [F, hj0, hje]
      · intro t; rw [surf_01t]
        simp only [curve, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_comm]
        congr 1
        by_cases hj0 : j = 0
        · subst hj0
          have := hL.p10
          simp only [curve_01, curve_10] at this
          simp [F, b₁, this]
        · by_cases hje : j = Fin.last e
          · subst hje
            have := hL.p11
            simp only [curve_01] at this
            simp only [F, hne_e.symm, ↓reduceIte, this, smul_smul, a₁, b₁]
            congr 1; field_simp [hγ]; rw [hhol, mul_comm]
          · simp [F, hj0, hje, hne_d.symm]
  · -- Part (2)
    intro d e F F'
    rw [sameBoundary_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      let G : Fin (d + 1) → Fin (e + 1) → V := fun k l =>
        F ⟨k.1 + 1, by omega⟩ ⟨l.1 + 1, by omega⟩ - F' ⟨k.1 + 1, by omega⟩ ⟨l.1 + 1, by omega⟩
      refine ⟨G, fun s t => ?_⟩
      rw [surf_pad]
      have hadd : ∀ s t : K × K, surf F' s t + surf (pad G) s t =
          surf (fun i j => F' i j + pad G i j) s t := by
        intro s' t'
        simp only [surf, curve, smul_add, Finset.sum_add_distrib]
      rw [hadd]
      refine ((surf_eq_iff _ _).mpr ?_) s t
      funext i j
      by_cases hi : 0 < (i : ℕ) ∧ (i : ℕ) < d + 2
      · by_cases hj : 0 < (j : ℕ) ∧ (j : ℕ) < e + 2
        · have hi' : (⟨i.1 - 1 + 1, by omega⟩ : Fin (d + 2 + 1)) = i := Fin.ext (by dsimp; omega)
          have hj' : (⟨j.1 - 1 + 1, by omega⟩ : Fin (e + 2 + 1)) = j := Fin.ext (by dsimp; omega)
          simp only [pad, dif_pos hi, dif_pos hj, G, hi', hj', add_sub_cancel]
        · simp only [pad, dif_pos hi, dif_neg hj, add_zero]
          by_cases hj0 : (j : ℕ) = 0
          · have : j = 0 := Fin.ext hj0; subst this; exact h1 i
          · have : j = Fin.last (e + 2) := Fin.ext (by simp; omega); subst this; exact h2 i
      · simp only [pad, dif_neg hi, add_zero]
        by_cases hi0 : (i : ℕ) = 0
        · have : i = 0 := Fin.ext hi0; subst this; exact h3 j
        · have : i = Fin.last (d + 2) := Fin.ext (by simp; omega); subst this; exact h4 j
    · rintro ⟨G, hG⟩
      have hFeq : F = fun i j => F' i j + pad G i j := (surf_eq_iff _ _).mp fun s t => by
        rw [hG s t, surf_pad]
        simp only [surf, curve, smul_add, Finset.sum_add_distrib]
      rw [hFeq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i; simp [pad]
      · intro i; simp [pad]
      · intro j; simp [pad]
      · intro j; simp [pad]
  · -- Part (3)
    intro d e hde F F' hsb
    rw [sameBoundary_iff] at hsb
    rcases hsb with ⟨h1, h2, h3, h4⟩
    funext i j
    rcases hde with rfl | rfl
    · have : i = 0 ∨ i = Fin.last 1 := by fin_cases i <;> simp
      rcases this with rfl | rfl
      · exact h3 j
      · exact h4 j
    · have : j = 0 ∨ j = Fin.last 1 := by fin_cases j <;> simp
      rcases this with rfl | rfl
      · exact h1 i
      · exact h2 i
