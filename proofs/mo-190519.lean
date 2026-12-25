import OMAStatements.S_mo_190519

open OMA.S_mo_190519

private lemma mul_e_e {G : Type} [Group G] (c : G → G → Circle) (g h : G) :
    mul c (e g) (e h) = Finsupp.single (g * h) (c g h : ℂ) := by
  dsimp only [mul, e]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_mul, one_mul]

private lemma mul_single_single {G : Type} [Group G] (c : G → G → Circle)
    (g h : G) (a b : ℂ) :
    mul c (Finsupp.single g a) (Finsupp.single h b) =
      Finsupp.single (g * h) (a * b * (c g h : ℂ)) := by
  simp [mul]

private lemma mul_lhs {G : Type} [Group G] (c : G → G → Circle) (g h k : G) :
    mul c (mul c (e g) (e h)) (e k) =
      Finsupp.single (g * h * k) ((c g h : ℂ) * (c (g * h) k : ℂ)) := by
  rw [mul_e_e, e, mul_single_single, mul_one]

private lemma mul_rhs {G : Type} [Group G] (c : G → G → Circle) (g h k : G) :
    mul c (e g) (mul c (e h) (e k)) =
      Finsupp.single (g * h * k) ((c h k : ℂ) * (c g (h * k) : ℂ)) := by
  rw [mul_e_e, e, mul_single_single, one_mul, mul_assoc]

private lemma mul_single_left_sum {G : Type} [Group G] (c : G → G → Circle)
    (x y : G →₀ ℂ) (z : G →₀ ℂ) :
    mul c (x + y) z = mul c x z + mul c y z := by
  classical
  dsimp only [mul]
  rw [Finsupp.sum_add_index']
  · intro g; simp
  · intro g a₁ a₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun h _ => ?_
    rw [← Finsupp.single_add]; congr 1; ring

private lemma mul_add_right {G : Type} [Group G] (c : G → G → Circle)
    (x y z : G →₀ ℂ) :
    mul c x (y + z) = mul c x y + mul c x z := by
  classical
  dsimp only [mul]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [Finsupp.sum_add_index']
  · intro h; simp
  · intro h b₁ b₂; rw [← Finsupp.single_add]; congr 1; ring

private lemma mul_zero_left {G : Type} [Group G] (c : G → G → Circle) (y : G →₀ ℂ) :
    mul c 0 y = 0 := by simp [mul]

private lemma mul_zero_right {G : Type} [Group G] (c : G → G → Circle) (x : G →₀ ℂ) :
    mul c x 0 = 0 := by simp [mul]

private lemma mul_assoc_of_cocycle {G : Type} [Group G] (c : G → G → Circle)
    (hc : ∀ g h k, c g h * c (g * h) k = c h k * c g (h * k))
    (x y z : G →₀ ℂ) : mul c (mul c x y) z = mul c x (mul c y z) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp [mul_zero_left]
  | add x₁ x₂ h₁ h₂ => simp only [mul_single_left_sum, h₁, h₂]
  | single g a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [mul_zero_left, mul_zero_right]
    | add y₁ y₂ h₁ h₂ =>
      simp only [mul_add_right, mul_single_left_sum, h₁, h₂]
    | single h b =>
      induction z using Finsupp.induction_linear with
      | zero => simp [mul_zero_right]
      | add z₁ z₂ h₁ h₂ => simp only [mul_add_right, h₁, h₂]
      | single k d =>
        simp only [mul_single_single, mul_assoc]
        congr 1
        have hcc : (c g h : ℂ) * (c (g * h) k : ℂ) = (c h k : ℂ) * (c g (h * k) : ℂ) :=
          congrArg Subtype.val (hc g h k)
        linear_combination (a * b * d) * hcc

private lemma realizes_iff_eq {G : Type} [Group G] (c : G → G → Circle)
    (ω : G → G → G → Circle) :
    Realizes c ω ↔ ∀ g h k, ω g h k = c g h * c (g * h) k / (c h k * c g (h * k)) := by
  constructor
  · intro h g h' k
    have hx := h g h' k
    rw [mul_lhs, mul_rhs, Finsupp.smul_single, smul_eq_mul] at hx
    have hval := congrArg (fun f : G →₀ ℂ => f (g * h' * k)) hx
    simp only [Finsupp.single_eq_same] at hval
    have hc : c g h' * c (g * h') k = ω g h' k * (c h' k * c g (h' * k)) := by
      apply Subtype.ext; push_cast; exact hval
    rw [eq_div_iff_mul_eq']
    exact hc.symm
  · intro h g h' k
    rw [mul_lhs, mul_rhs, Finsupp.smul_single, smul_eq_mul]
    congr 1
    have hcc : c g h' * c (g * h') k = ω g h' k * (c h' k * c g (h' * k)) := by
      rw [h g h' k, div_mul_cancel]
    exact congrArg Subtype.val hcc

theorem OMA.solution : type_of% @OMA.S_mo_190519.main := by
  refine ⟨?_, ?_, ?_⟩
  -- (1) Associativity iff 2-cocycle
  · intro G _ c
    constructor
    · intro hassoc g h k
      have hx := hassoc (e g) (e h) (e k)
      rw [mul_lhs, mul_rhs] at hx
      have hval := congrArg (fun f : G →₀ ℂ => f (g * h * k)) hx
      simp only [Finsupp.single_eq_same] at hval
      apply Subtype.ext; push_cast; exact hval
    · exact mul_assoc_of_cocycle c
  -- (2) Realizes iff coboundary, and implies pentagon
  · intro G _ c ω
    refine ⟨realizes_iff_eq c ω, fun hR g h k l => ?_⟩
    have h := (realizes_iff_eq c ω).mp hR
    simp only [h]
    apply Subtype.ext; push_cast [mul_assoc]
    have hnz : ∀ a b : G, (c a b : ℂ) ≠ 0 := fun a b => Circle.coe_ne_zero (c a b)
    field_simp [hnz]
  -- (3) Nontrivial 3-cocycle on ZMod 2
  · let neg1 : Circle := ⟨-1, show (-1 : ℂ) ∈ Submonoid.unitSphere ℂ by
      change (-1 : ℂ) ∈ Metric.sphere 0 1; rw [mem_sphere_zero_iff_norm]; norm_num⟩
    have hneg1_sq : neg1 * neg1 = 1 := by
      apply Subtype.ext; change (-1 : ℂ) * (-1) = 1; norm_num
    let ω : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Circle :=
      fun g h k =>
        if g = Multiplicative.ofAdd 1 ∧ h = Multiplicative.ofAdd 1 ∧ k = Multiplicative.ofAdd 1
        then neg1 else 1
    refine ⟨ω, ?_, ?_, ?_⟩
    · intro g h k l
      have h1 : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
      have hxx : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
        rw [← ofAdd_add]; decide
      have hne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide
      rcases h1 g with rfl | rfl <;> rcases h1 h with rfl | rfl <;>
        rcases h1 k with rfl | rfl <;> rcases h1 l with rfl | rfl <;>
        simp [ω, hxx, hne, hneg1_sq]
    · intro g h k
      dsimp only [ω]
      split_ifs
      · rw [sq, hneg1_sq]
      · simp
    · intro c hR
      have h := (realizes_iff_eq c ω).mp hR
      let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
      have hxx : x * x = 1 := by rw [show x = Multiplicative.ofAdd 1 from rfl, ← ofAdd_add]; decide
      have h1 := h x x x
      have h2 := h x 1 x
      have hprod : ω x x x * ω x 1 x = 1 := by
        rw [h1, h2, hxx, mul_one, one_mul]
        apply Subtype.ext; push_cast
        have hnz : ∀ a b, (c a b : ℂ) ≠ 0 := fun a b => Circle.coe_ne_zero (c a b)
        field_simp [hnz]
      have hval : ω x x x * ω x 1 x = neg1 := by
        have hne : (1 : Multiplicative (ZMod 2)) ≠ x := by decide
        simp [ω, x, hne]
      rw [hval] at hprod
      have := congrArg Subtype.val hprod
      change (-1 : ℂ) = 1 at this
      norm_num at this
