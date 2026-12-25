import OMAStatements.S_mo_471755
import Mathlib

open OMA.S_mo_471755 CategoryTheory Limits

private lemma charP_nsmul_eq_zero_of_linear {l : ℕ} {k : Type} [Field k] [CharP k l]
    {P : Type 1} [Category.{0} P] [Preadditive P] [Linear k P] {X Y : P} (f : X ⟶ Y) :
    l • f = 0 := by
  have h1 : (l : k) • f = l • f := Nat.cast_smul_eq_nsmul k l f
  rw [← h1, CharP.cast_eq_zero k l, zero_smul]

private lemma nontrivial_of_isSimpleModule {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
    (h : IsSimpleModule R V) : Nontrivial V := by
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have hbt : (⊥ : Submodule R V) ≠ ⊤ := h.1.bot_ne_top
  exact hbt (Subsingleton.elim _ _)

theorem OMA.solution : type_of% @OMA.S_mo_471755.main := by
  intro l hl k K _ _ _ _
  have hl_ne_K : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr hl.out.ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1)
    intro P D _ _ _ _ _ _
    constructor
    · intro F _ X
      rw [IsZero.iff_id_eq_zero]
      have h0 : l • (𝟙 (F.obj X)) = 0 := by
        calc l • (𝟙 (F.obj X)) = l • F.map (𝟙 X) := by rw [F.map_id]
          _ = F.map (l • 𝟙 X) := F.map_nsmul.symm
          _ = F.map 0 := by rw [charP_nsmul_eq_zero_of_linear (k := k)]
          _ = 0 := F.map_zero _ _
      have h0K : (l : K) • (𝟙 (F.obj X)) = 0 := by rwa [Nat.cast_smul_eq_nsmul]
      have := congrArg ((l : K)⁻¹ • ·) h0K
      simpa [smul_smul, inv_mul_cancel₀ hl_ne_K] using this
    · intro G _ Y
      rw [IsZero.iff_id_eq_zero]
      have h1 : 𝟙 Y = l • ((l : K)⁻¹ • 𝟙 Y) := by
        rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hl_ne_K, one_smul]
      calc 𝟙 (G.obj Y) = G.map (𝟙 Y) := (G.map_id Y).symm
        _ = G.map (l • ((l : K)⁻¹ • 𝟙 Y)) := by rw [← h1]
        _ = l • G.map ((l : K)⁻¹ • 𝟙 Y) := G.map_nsmul
        _ = 0 := charP_nsmul_eq_zero_of_linear (k := k) _
  · -- (2)
    intro W _ _
    classical
    have : Fintype W := Fintype.ofFinite W
    constructor
    · intro hdvd hss
      let N : MonoidAlgebra k W := ∑ w : W, MonoidAlgebra.of k W w
      have hmul_N : ∀ g : W, MonoidAlgebra.of k W g * N = N := by
        intro g
        simp only [N, Finset.mul_sum, ← map_mul]
        exact Equiv.sum_comp (Equiv.mulLeft g) (fun w => MonoidAlgebra.of k W w)
      have hcard_zero : (Fintype.card W : k) = 0 := by
        rw [← Nat.card_eq_fintype_card]
        obtain ⟨m, hm⟩ := hdvd
        rw [hm, Nat.cast_mul, CharP.cast_eq_zero k l, zero_mul]
      have hN_sq : N * N = 0 := by
        calc N * N = ∑ w : W, MonoidAlgebra.of k W w * N := Finset.sum_mul _ _ _
          _ = ∑ _ : W, N := by simp_rw [hmul_N]
          _ = (Fintype.card W : MonoidAlgebra k W) * N := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = ((Fintype.card W : k) • (1 : MonoidAlgebra k W)) * N := by
                rw [Algebra.smul_def, mul_one, map_natCast]
          _ = 0 := by rw [hcard_zero, zero_smul, zero_mul]
      have hmul_left_N : ∀ a : MonoidAlgebra k W, ∃ c : k, a * N = c • N := by
        intro a
        induction a using MonoidAlgebra.induction_linear with
        | zero => exact ⟨0, by simp⟩
        | add x y hx hy =>
          obtain ⟨cx, hx⟩ := hx; obtain ⟨cy, hy⟩ := hy
          exact ⟨cx + cy, by rw [add_mul, hx, hy, add_smul]⟩
        | single w c =>
          refine ⟨c, ?_⟩
          have : MonoidAlgebra.single w c = c • MonoidAlgebra.of k W w := by
            simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]
          rw [this, smul_mul_assoc, hmul_N]
      let I : Ideal (MonoidAlgebra k W) :=
        { carrier := {x | ∃ c : k, x = c • N}
          add_mem' := fun {x y} ⟨cx, hx⟩ ⟨cy, hy⟩ => ⟨cx + cy, by rw [hx, hy, add_smul]⟩
          zero_mem' := ⟨0, by simp⟩
          smul_mem' := fun a {x} ⟨cx, hx⟩ => by
            obtain ⟨ca, ha⟩ := hmul_left_N a
            exact ⟨cx * ca, by rw [smul_eq_mul, hx, mul_smul_comm, ha, smul_smul]⟩ }
      have hN_mem : N ∈ I := ⟨1, by simp⟩
      haveI := hss
      obtain ⟨J, hcompl⟩ := exists_isCompl (I : Submodule (MonoidAlgebra k W) (MonoidAlgebra k W))
      have h1 : (1 : MonoidAlgebra k W) ∈ I ⊔ J := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨e, heI, f, hfJ, hef⟩ := Submodule.mem_sup.mp h1
      obtain ⟨ce, hce⟩ := heI
      have hN_ne : N ≠ 0 := by
        intro h0
        have := congrArg (fun x : MonoidAlgebra k W => x.coeff 1) h0
        simp only [N, MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply,
          MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero,
          Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.zero_apply] at this
        simp at this
      have hN_in_J : N ∈ J := by
        have h1' : N = N * e + N * f := by rw [← mul_add, hef, mul_one]
        have hNe0 : N * e = 0 := by rw [hce, mul_smul_comm, hN_sq, smul_zero]
        rw [hNe0, zero_add] at h1'
        rw [h1']
        exact J.smul_mem N hfJ
      have hN_bot : N ∈ (⊥ : Submodule (MonoidAlgebra k W) (MonoidAlgebra k W)) :=
        hcompl.inf_eq_bot ▸ ⟨hN_mem, hN_in_J⟩
      exact hN_ne hN_bot
    · have : NeZero (Nat.card W : K) := ⟨by
        rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
      infer_instance
  · -- (3)
    intro W _ _ hcomm hP V _ _ hsimp
    intro w v
    obtain ⟨m, hm⟩ := hP w
    let x : MonoidAlgebra k W := MonoidAlgebra.of k W w - 1
    have hx_nil : x ^ (l ^ m) = 0 := by
      let ev : Polynomial k →ₐ[k] MonoidAlgebra k W :=
        Polynomial.aeval (MonoidAlgebra.of k W w)
      have hpoly : ∀ r : ℕ, ((Polynomial.X - 1 : Polynomial k) ^ (l ^ r)) =
          Polynomial.X ^ (l ^ r) - 1 := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [pow_succ, pow_mul, ih, sub_pow_char, one_pow, ← pow_mul]
      have hev := congrArg ev (hpoly m)
      have h1 : (MonoidAlgebra.of k W w - 1) ^ (l ^ m) = MonoidAlgebra.of k W (w ^ (l ^ m)) - 1 := by
        simpa [ev] using hev
      rw [h1, hm, map_one, sub_self]
    have hx_comm : ∀ a : MonoidAlgebra k W, a * x = x * a := by
      intro a
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz => rw [add_mul, mul_add, hy, hz]
      | single g c =>
        have hgw : MonoidAlgebra.of k W g * MonoidAlgebra.of k W w =
            MonoidAlgebra.of k W w * MonoidAlgebra.of k W g := by
          rw [← map_mul, ← map_mul, hcomm g w]
        have : MonoidAlgebra.single g c = c • MonoidAlgebra.of k W g := by
          simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]
        rw [this, smul_mul_assoc, mul_smul_comm]
        congr 1
        simp only [x, mul_sub, sub_mul, mul_one, one_mul, hgw]
    let M : Submodule (MonoidAlgebra k W) V :=
      { carrier := {u | ∃ z : V, u = x • z}
        add_mem' := fun {u₁ u₂} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => ⟨z₁ + z₂, by rw [hz₁, hz₂, smul_add]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun a {u} ⟨z, hz⟩ =>
          ⟨a • z, by rw [hz, smul_smul, hx_comm a, ← smul_smul]⟩ }
    have hM_ne_top : M ≠ ⊤ := by
      intro htop
      have hpow_mem : ∀ r : ℕ, ∀ u : V, ∃ z : V, u = x ^ r • z := by
        intro r
        induction r with
        | zero => intro u; exact ⟨u, by simp⟩
        | succ r ih =>
          intro u
          obtain ⟨y, hy⟩ := ih u
          have hyM : y ∈ M := by rw [htop]; trivial
          obtain ⟨z, hz⟩ := hyM
          exact ⟨z, by rw [hy, hz, smul_smul, pow_succ]⟩
      have : Nontrivial V := nontrivial_of_isSimpleModule hsimp
      obtain ⟨u, hu⟩ := exists_ne (0 : V)
      obtain ⟨z, hz⟩ := hpow_mem (l ^ m) u
      rw [hx_nil, zero_smul] at hz
      exact hu hz
    have hM_bot : M = ⊥ := (hsimp.eq_bot_or_eq_top M).resolve_right hM_ne_top
    have hx_mem : x • v ∈ M := ⟨v, rfl⟩
    rw [hM_bot] at hx_mem
    have : MonoidAlgebra.of k W w • v - v = 0 := by simpa [x, sub_smul] using hx_mem
    exact sub_eq_zero.mp this
  · -- (4)
    intro W _ _ _
    classical
    have : Fintype W := Fintype.ofFinite W
    have : NeZero (Nat.card W : K) := ⟨by
      rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
    let aug : MonoidAlgebra K W →ₐ[K] K := MonoidAlgebra.lift K K W (1 : W →* K)
    let I : Submodule (MonoidAlgebra K W) (MonoidAlgebra K W) :=
      { carrier := {x | aug x = 0}
        add_mem' := fun {x y} hx hy => by change aug (x + y) = 0; rw [map_add, hx, hy, add_zero]
        zero_mem' := by change aug 0 = 0; exact map_zero aug
        smul_mem' := fun a {x} hx => by change aug (a * x) = 0; rw [map_mul, hx, mul_zero] }
    have hI_ne_bot : I ≠ ⊥ := by
      obtain ⟨w, hw⟩ := exists_ne (1 : W)
      intro hbot
      have hmem : MonoidAlgebra.of K W w - 1 ∈ I := by
        change aug (MonoidAlgebra.of K W w - 1) = 0
        simp [aug]
      rw [hbot] at hmem
      have h0 : (MonoidAlgebra.of K W w - 1 : MonoidAlgebra K W) = 0 := hmem
      have hc := congrArg (fun x : MonoidAlgebra K W => x.coeff w) h0
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.one_def, hw.symm] at hc
    obtain ⟨V, hVI, hVsimp⟩ : ∃ V : Submodule (MonoidAlgebra K W) (MonoidAlgebra K W),
        V ≤ I ∧ IsSimpleModule (MonoidAlgebra K W) V := by
      have : Nontrivial I := by
        by_contra hnt
        rw [not_nontrivial_iff_subsingleton] at hnt
        apply hI_ne_bot
        ext x; constructor
        · intro hx; exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : I) 0)
        · intro hx; rw [hx]; exact I.zero_mem
      obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule (MonoidAlgebra K W) I)
      rw [← isSimpleModule_iff_isAtom] at hS
      refine ⟨S.map I.subtype, fun x ⟨y, _, hyx⟩ => hyx ▸ y.2, ?_⟩
      exact (Submodule.equivMapOfInjective I.subtype I.subtype_injective S).isSimpleModule_iff.mp hS
    refine ⟨V, inferInstance, inferInstance, hVsimp, ?_⟩
    intro htriv
    have : Nontrivial V := nontrivial_of_isSimpleModule hVsimp
    obtain ⟨⟨v, hvI⟩, hv_ne⟩ := exists_ne (0 : V)
    have hcoeff_eq : ∀ g : W, v.coeff g = v.coeff 1 := by
      intro g
      have hsm : MonoidAlgebra.of K W g • v = v := congrArg Subtype.val (htriv g ⟨v, hvI⟩)
      have hc := congrArg (fun x : MonoidAlgebra K W => x.coeff g) hsm
      change (MonoidAlgebra.of K W g * v).coeff g = v.coeff g at hc
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply] at hc
      simpa using hc.symm
    have haug_v : ∀ x : MonoidAlgebra K W, aug x = ∑ g : W, x.coeff g := by
      intro x
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy, Finset.sum_add_distrib]
      | single w c =>
        simp [aug, MonoidAlgebra.coeff_single]
    have hv0 : aug v = 0 := hVI hvI
    rw [haug_v v] at hv0
    simp_rw [hcoeff_eq] at hv0
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hv0
    have hv1 : v.coeff 1 = 0 :=
      (mul_eq_zero.mp hv0).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    apply hv_ne; apply Subtype.ext; apply MonoidAlgebra.coeff_injective; ext g
    rw [hcoeff_eq g, hv1]; rfl
