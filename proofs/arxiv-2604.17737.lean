import OMAStatements.S_arxiv_2604_17737
import Mathlib

open OMA.S_arxiv_2604_17737

private lemma rels_powers {G : Type} [Group G] (m n : ℕ) (x y : G)
    (h1 : x * y * x = y * x * y) (h2 : x ^ m = y ^ n) : x ^ m = x ^ n ∧ y ^ m = y ^ n := by
  let c : G := x * y * x
  have hcx : c * x = y * c := by
    calc (x * y * x) * x = (y * x * y) * x := by rw [h1]
      _ = y * (x * y * x) := by group
  have hcy : c * y = x * c := by
    calc (x * y * x) * y = x * (y * x * y) := by group
      _ = x * (x * y * x) := by rw [← h1]
  have hcx_pow : ∀ k : ℕ, c * x ^ k = y ^ k * c := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc c * x ^ (k + 1) = (c * x ^ k) * x := by rw [pow_succ]; group
        _ = y ^ k * (c * x) := by rw [ih]; group
        _ = y ^ (k + 1) * c := by rw [hcx, pow_succ]; group
  have hcy_pow : ∀ k : ℕ, c * y ^ k = x ^ k * c := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc c * y ^ (k + 1) = (c * y ^ k) * y := by rw [pow_succ]; group
        _ = x ^ k * (c * y) := by rw [ih]; group
        _ = x ^ (k + 1) * c := by rw [hcy, pow_succ]; group
  have hcomm_x : Commute x (x ^ m) := Commute.self_pow x m
  have hcomm_y : Commute y (x ^ m) := by rw [h2]; exact Commute.self_pow y n
  have hcomm_c : Commute c (x ^ m) := (hcomm_x.mul_left hcomm_y).mul_left hcomm_x
  have hym : y ^ m = x ^ m := by
    have h := hcx_pow m
    rw [hcomm_c.eq] at h
    exact (mul_right_cancel h).symm
  have hxn : x ^ n = x ^ m := by
    have h := hcy_pow n
    rw [← h2, hcomm_c.eq] at h
    exact (mul_right_cancel h).symm
  exact ⟨hxn.symm, hym.trans h2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_17737.main := by
  intro m n
  refine ⟨?_, fun G _ x y h1 h2 => rels_powers m n x y h1 h2⟩
  constructor
  · intro hsub
    let d : ℕ := if m ≤ n then n - m else m - n
    have hd_eq : (m : ZMod d) = (n : ZMod d) := by
      by_cases h : m ≤ n
      · have : n = m + d := by dsimp only [d]; rw [if_pos h]; omega
        rw [this, Nat.cast_add, ZMod.natCast_self, add_zero]
      · have : m = n + d := by dsimp only [d]; rw [if_neg h]; omega
        rw [this, Nat.cast_add, ZMod.natCast_self, add_zero]
    let f : FreeGroup (Fin 2) →* Multiplicative (ZMod d) :=
      FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ZMod d)
    have hf_rels : ∀ r ∈ rels m n, f r = 1 := by
      rintro r (rfl | rfl)
      · simp [f]
      · simp only [f, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
        rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_neg, ← ofAdd_add, nsmul_eq_mul, nsmul_eq_mul,
          mul_one, mul_one, hd_eq, add_neg_cancel]
        rfl
    let φ : PresentedGroup (rels m n) →* Multiplicative (ZMod d) :=
      PresentedGroup.toGroup hf_rels
    have h10 : (1 : ZMod d) = 0 := by
      have hsub_eq : PresentedGroup.of (rels := rels m n) 0 = 1 := Subsingleton.elim _ _
      have := congrArg (fun g => Multiplicative.toAdd (φ g)) hsub_eq
      simpa [φ, f, PresentedGroup.toGroup.of] using this
    have hd1 : d = 1 := by
      cases hd : d with
      | zero =>
        rw [hd] at h10
        exact absurd (show (1 : ℤ) = 0 from h10) (by decide)
      | succ k =>
        rw [hd] at h10
        have : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
        have hval := congrArg ZMod.val h10
        rw [ZMod.val_zero] at hval
        by_cases hk : k = 0
        · subst hk; rfl
        · have h1v : (1 : ZMod (k + 1)).val = 1 := ZMod.val_one'' (by omega)
          rw [h1v] at hval; omega
    dsimp only [d] at hd1
    split_ifs at hd1 with h <;> omega
  · intro hcons
    let x : PresentedGroup (rels m n) := PresentedGroup.of 0
    let y : PresentedGroup (rels m n) := PresentedGroup.of 1
    have hr1 : x * y * x = y * x * y := by
      have h := PresentedGroup.one_of_mem (rels := rels m n) (Or.inl rfl)
      exact eq_of_mul_inv_eq_one (by simpa [x, y, PresentedGroup.of, map_mul, map_inv] using h)
    have hr2 : x ^ m = y ^ n := by
      have h := PresentedGroup.one_of_mem (rels := rels m n) (Or.inr rfl)
      exact eq_of_mul_inv_eq_one (by simpa [x, y, PresentedGroup.of, map_mul, map_inv, map_pow] using h)
    have ⟨hxm, _⟩ := rels_powers m n x y hr1 hr2
    have hx1 : x = 1 := by
      rcases hcons with rfl | rfl
      · rw [pow_succ] at hxm; exact mul_left_cancel (hxm.trans (mul_one _).symm)
      · rw [pow_succ] at hxm; exact mul_left_cancel (hxm.symm.trans (mul_one _).symm)
    have hy1 : y = 1 := by
      rw [hx1, one_mul, mul_one] at hr1
      exact mul_left_cancel (hr1.symm.trans (mul_one y).symm)
    have heq_one : ∀ g : PresentedGroup (rels m n), g = 1 := by
      have hmk : ∀ w : FreeGroup (Fin 2), PresentedGroup.mk (rels m n) w = 1 := fun w => by
        induction w using FreeGroup.induction_on with
        | C1 => exact map_one _
        | of i => fin_cases i <;> [exact hx1; exact hy1]
        | inv_of i ih => rw [map_inv, ih, inv_one]
        | mul a b iha ihb => rw [map_mul, iha, ihb, one_mul]
      intro g; induction g using QuotientGroup.induction_on with | H w => exact hmk w
    exact ⟨fun a b => (heq_one a).trans (heq_one b).symm⟩
