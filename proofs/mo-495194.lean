import OMAStatements.S_mo_495194
import Mathlib

open Complex OMA.S_mo_495194

theorem OMA.solution : type_of% @OMA.S_mo_495194.main := by
  let b : Fin 4 → V2 := ![(1, 0), (0, 1), (I, I), (I, -I)]
  let equivR : (Fin 4 → ℝ) ≃ₗ[ℝ] V2 :=
    { toFun := fun c => (⟨c 0, c 2 + c 3⟩, ⟨c 1, c 2 - c 3⟩)
      invFun := fun v => ![v.1.re, v.2.re, (v.1.im + v.2.im) / 2, (v.1.im - v.2.im) / 2]
      left_inv := fun c => by
        funext i; fin_cases i <;> simp <;> ring
      right_inv := fun v => by
        apply Prod.ext <;> apply Complex.ext <;> simp <;> ring
      map_add' := fun c d => by
        apply Prod.ext <;> apply Complex.ext <;> simp <;> ring
      map_smul' := fun r c => by
        apply Prod.ext <;> apply Complex.ext <;> simp <;> ring }
  let basis4 : Module.Basis (Fin 4) ℝ V2 := (Pi.basisFun ℝ (Fin 4)).map equivR
  have hbasis_apply : ∀ i : Fin 4, basis4 i = b i := by
    intro i; fin_cases i <;> apply Prod.ext <;> apply Complex.ext <;> simp [basis4, equivR, b]
  let Λ : AddSubgroup V2 :=
    { carrier := {v | ∃ c : Fin 4 → ℤ, v = ∑ i : Fin 4, (c i : ℝ) • b i}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {x y} ⟨cx, hx⟩ ⟨cy, hy⟩ =>
        ⟨cx + cy, by
          rw [hx, hy, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.add_apply, Int.cast_add, add_smul]⟩
      neg_mem' := fun {x} ⟨cx, hx⟩ =>
        ⟨-cx, by
          rw [hx, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.neg_apply, Int.cast_neg, neg_smul]⟩ }
  let σ : V2 ≃ₗ[ℂ] V2 :=
    { toFun := fun v => (v.2, v.1)
      invFun := fun v => (v.2, v.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ι : ℂ →ₗ[ℂ] V2 :=
    { toFun := fun z => (z, z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmem_Λ_iff : ∀ v : V2, v ∈ Λ ↔
      (∃ c0 : ℤ, v.1.re = c0) ∧ (∃ c1 : ℤ, v.2.re = c1) ∧
      (∃ c2 : ℤ, (v.1.im + v.2.im) / 2 = c2) ∧ (∃ c3 : ℤ, (v.1.im - v.2.im) / 2 = c3) := by
    intro v
    constructor
    · rintro ⟨c, hc⟩
      have h1r : v.1.re = (c 0 : ℝ) := by
        have := congrArg (fun u : V2 => u.1.re) hc
        simpa [Fin.sum_univ_four, b] using this
      have h2r : v.2.re = (c 1 : ℝ) := by
        have := congrArg (fun u : V2 => u.2.re) hc
        simpa [Fin.sum_univ_four, b] using this
      have h1i : v.1.im = (c 2 : ℝ) + (c 3 : ℝ) := by
        have := congrArg (fun u : V2 => u.1.im) hc
        simpa [Fin.sum_univ_four, b] using this
      have h2i : v.2.im = (c 2 : ℝ) - (c 3 : ℝ) := by
        have := congrArg (fun u : V2 => u.2.im) hc
        simp [Fin.sum_univ_four, b] at this
        linarith
      exact ⟨⟨c 0, h1r⟩, ⟨c 1, h2r⟩, ⟨c 2, by linarith⟩, ⟨c 3, by linarith⟩⟩
    · rintro ⟨⟨c0, h0⟩, ⟨c1, h1⟩, ⟨c2, h2⟩, ⟨c3, h3⟩⟩
      refine ⟨![c0, c1, c2, c3], ?_⟩
      apply Prod.ext <;> apply Complex.ext
      · simp [Fin.sum_univ_four, b, h0]
      · simp [Fin.sum_univ_four, b]; linarith
      · simp [Fin.sum_univ_four, b, h1]
      · simp [Fin.sum_univ_four, b]; linarith
  have hmem_L1_iff : ∀ z : ℂ, z ∈ fixedLattice Λ ι ↔
      (∃ a : ℤ, z.re = a) ∧ (∃ b' : ℤ, z.im = b') := by
    intro z
    change ι z ∈ Λ ↔ _
    rw [hmem_Λ_iff]
    constructor
    · rintro ⟨⟨c0, h0⟩, _, ⟨c2, h2⟩, _⟩
      exact ⟨⟨c0, h0⟩, ⟨c2, by dsimp [ι] at h2; linarith⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b', hb⟩⟩
      exact ⟨⟨a, ha⟩, ⟨a, ha⟩, ⟨b', by dsimp [ι]; linarith⟩, ⟨0, by dsimp [ι]; simp⟩⟩
  have hmem_dual1_iff : ∀ w : ℂ, w ∈ dualLattice1 (fixedLattice Λ ι) ↔
      (∃ a : ℤ, w.re = a) ∧ (∃ b' : ℤ, w.im = b') := by
    intro w
    constructor
    · intro hw
      have h1 : (1 : ℂ) ∈ fixedLattice Λ ι := (hmem_L1_iff 1).mpr ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
      have hI : I ∈ fixedLattice Λ ι := (hmem_L1_iff I).mpr ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
      obtain ⟨m, hm⟩ := hw 1 h1
      obtain ⟨n, hn⟩ := hw I hI
      exact ⟨⟨-n, by simp [pairing1] at hn; push_cast; linarith⟩,
        ⟨m, by simp [pairing1] at hm; exact hm⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b', hb⟩⟩ z hz
      obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := (hmem_L1_iff z).mp hz
      refine ⟨b' * c - a * d, ?_⟩
      simp only [pairing1, Complex.mul_im, Complex.conj_re, Complex.conj_im, ha, hb, hc, hd]
      push_cast; ring
  have hmem_L2_iff : ∀ w : ℂ, w ∈ fixedLattice (dualLattice Λ) ι ↔
      (∃ a : ℤ, 2 * w.re = a) ∧ (∃ b' : ℤ, w.im = b') := by
    intro w
    change (w, w) ∈ dualLattice Λ ↔ _
    constructor
    · intro hw
      have hb0 : b 0 ∈ Λ := ⟨![1, 0, 0, 0], by simp [Fin.sum_univ_four]⟩
      have hb2 : b 2 ∈ Λ := ⟨![0, 0, 1, 0], by simp [Fin.sum_univ_four]⟩
      obtain ⟨m, hm⟩ := hw (b 0) hb0
      obtain ⟨n, hn⟩ := hw (b 2) hb2
      refine ⟨⟨-n, ?_⟩, ⟨m, ?_⟩⟩
      · simp [pairing, b] at hn; push_cast; linarith
      · simp [pairing, b] at hm; exact hm
    · rintro ⟨⟨a, ha⟩, ⟨b', hb⟩⟩ z hz
      obtain ⟨⟨c0, h0⟩, ⟨c1, h1⟩, ⟨c2, h2⟩, ⟨c3, h3⟩⟩ := (hmem_Λ_iff z).mp hz
      refine ⟨b' * (c0 + c1) - a * c2, ?_⟩
      simp only [pairing, Complex.mul_im, Complex.conj_re, Complex.conj_im, h0, h1, hb]
      have hz1i : z.1.im = (c2 : ℝ) + (c3 : ℝ) := by linarith
      have hz2i : z.2.im = (c2 : ℝ) - (c3 : ℝ) := by linarith
      rw [hz1i, hz2i]
      have hmul : (2 * w.re) * (c2 : ℝ) = (a : ℝ) * (c2 : ℝ) := by rw [ha]
      push_cast; linarith
  have hfull1 : ∀ (c : ℝ), 0 < c → ∀ L : AddSubgroup ℂ,
      (∀ z : ℂ, z ∈ L ↔ (∃ a : ℤ, c * z.re = a) ∧ (∃ b' : ℤ, z.im = b')) →
      IsFullLattice1 L := by
    intro c hc L hL
    let e1 : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ :=
      { toFun := fun f => ⟨f 0 / c, f 1⟩
        invFun := fun z => ![c * z.re, z.im]
        left_inv := fun f => by
          funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hc.ne']
        right_inv := fun z => by
          apply Complex.ext <;> simp [mul_div_cancel_left₀ _ hc.ne']
        map_add' := fun f g => by apply Complex.ext <;> simp [add_div]
        map_smul' := fun r f => by apply Complex.ext <;> simp [mul_div_assoc] }
    refine ⟨(Pi.basisFun ℝ (Fin 2)).map e1, fun z => ?_⟩
    rw [hL z]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b', hb⟩⟩
      refine ⟨![a, b'], ?_⟩
      apply Complex.ext
      · simp [Fin.sum_univ_two, e1]; rw [← ha]; field_simp [hc.ne']
      · simp [Fin.sum_univ_two, e1, hb]
    · rintro ⟨f, hf⟩
      refine ⟨⟨f 0, ?_⟩, ⟨f 1, ?_⟩⟩
      · have := congrArg Complex.re hf
        simp [Fin.sum_univ_two, e1] at this
        rw [this]; field_simp [hc.ne']
      · have := congrArg Complex.im hf
        simpa [Fin.sum_univ_two, e1] using this
  refine ⟨Λ, σ, σ, ι, ι, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsFullLattice Λ
    exact ⟨basis4, fun v => by simp only [Λ, hbasis_apply]; rfl⟩
  · -- HasStdRiemannForm Λ
    refine ⟨1, one_pos, fun u hu v hv => ?_⟩
    obtain ⟨⟨u0, hu0⟩, ⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩⟩ := (hmem_Λ_iff u).mp hu
    obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩ := (hmem_Λ_iff v).mp hv
    refine ⟨(u2 + u3) * v0 - u0 * (v2 + v3) + (u2 - u3) * v1 - u1 * (v2 - v3), ?_⟩
    have hui1 : u.1.im = (u2 : ℝ) + (u3 : ℝ) := by linarith
    have hui2 : u.2.im = (u2 : ℝ) - (u3 : ℝ) := by linarith
    have hvi1 : v.1.im = (v2 : ℝ) + (v3 : ℝ) := by linarith
    have hvi2 : v.2.im = (v2 : ℝ) - (v3 : ℝ) := by linarith
    simp only [Nat.cast_one, one_mul, pairing, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      hu0, hu1, hui1, hui2, hv0, hv1, hvi1, hvi2]
    push_cast; ring
  · -- σ^2 = id
    ext ⟨a, b'⟩ <;> rfl
  · -- pairing (σ w) z = pairing w (σ z)
    intro w z; simp only [pairing, σ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; ring
  · -- σ preserves Λ
    intro v hv
    obtain ⟨⟨c0, h0⟩, ⟨c1, h1⟩, ⟨c2, h2⟩, ⟨c3, h3⟩⟩ := (hmem_Λ_iff v).mp hv
    exact (hmem_Λ_iff (σ v)).mpr ⟨⟨c1, h1⟩, ⟨c0, h0⟩,
      ⟨c2, by dsimp [σ]; linarith⟩, ⟨-c3, by dsimp [σ]; push_cast; linarith⟩⟩
  · -- ι injective
    intro x y h; exact congrArg Prod.fst h
  · -- σ v = v ↔ ∃ z, v = ι z
    intro ⟨a, b'⟩
    constructor
    · intro h; exact ⟨a, by have : b' = a := congrArg Prod.fst h; subst this; rfl⟩
    · rintro ⟨z, hz⟩; have h1 : a = z := congrArg Prod.fst hz
      have h2 : b' = z := congrArg Prod.snd hz; subst h1 h2; rfl
  · -- ιDual injective
    intro x y h; exact congrArg Prod.fst h
  · -- σDual w = w ↔ ∃ z, w = ιDual z
    intro ⟨a, b'⟩
    constructor
    · intro h; exact ⟨a, by have : b' = a := congrArg Prod.fst h; subst this; rfl⟩
    · rintro ⟨z, hz⟩; have h1 : a = z := congrArg Prod.fst hz
      have h2 : b' = z := congrArg Prod.snd hz; subst h1 h2; rfl
  · -- IsFullLattice1 (fixedLattice Λ ι)
    exact hfull1 1 one_pos _ fun z => by simpa using hmem_L1_iff z
  · -- IsFullLattice1 (fixedLattice (dualLattice Λ) ι)
    exact hfull1 2 (by norm_num) _ hmem_L2_iff
  · -- Torus1Isogenous (dualLattice1 L1) L2
    refine ⟨1, one_ne_zero, fun u hu => ?_⟩
    obtain ⟨⟨a, ha⟩, ⟨b', hb⟩⟩ := (hmem_dual1_iff u).mp hu
    exact (hmem_L2_iff (1 * u)).mpr ⟨⟨2 * a, by simp [ha]⟩, ⟨b', by simp [hb]⟩⟩
  · -- ¬ Torus1Iso (dualLattice1 L1) L2
    rintro ⟨α, hα, hiff⟩
    have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ fixedLattice (dualLattice Λ) ι :=
      (hmem_L2_iff _).mpr ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
    obtain ⟨u, hu, hu_eq⟩ := (hiff _).mp hhalf
    have hIu : I * u ∈ dualLattice1 (fixedLattice Λ ι) := by
      obtain ⟨⟨a, ha⟩, ⟨b', hb⟩⟩ := (hmem_dual1_iff u).mp hu
      exact (hmem_dual1_iff (I * u)).mpr ⟨⟨-b', by simp [hb]⟩, ⟨a, by simp [ha]⟩⟩
    have hIhalf : I * ((1 / 2 : ℝ) : ℂ) ∈ fixedLattice (dualLattice Λ) ι :=
      (hiff _).mpr ⟨I * u, hIu, by rw [hu_eq]; ring⟩
    obtain ⟨_, ⟨k, hk⟩⟩ := (hmem_L2_iff _).mp hIhalf
    have hk_eq : (k : ℝ) = 1 / 2 := by
      have : (I * ((1 / 2 : ℝ) : ℂ)).im = 1 / 2 := by simp
      linarith
    have h2k : (2 * k : ℤ) = (1 : ℤ) := by
      have : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
