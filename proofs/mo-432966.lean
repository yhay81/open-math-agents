import OMAStatements.S_mo_432966
import Mathlib

open OMA.S_mo_432966

theorem OMA.solution : type_of% @OMA.S_mo_432966.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1)
    intro G X _ _ _ _ H g x hg hprop hwpd
    have hinf : ∀ n : ℤ, n ≠ 0 → g ^ n ≠ 1 := by
      intro n hn hgn
      have hsub : Set.range (fun k : ℤ => k * n) ⊆ {m : ℤ | dist x (g ^ m • x) ≤ 0} := by
        rintro _ ⟨k, rfl⟩
        change dist x (g ^ (k * n) • x) ≤ 0
        rw [mul_comm, zpow_mul, hgn, one_zpow, one_smul, dist_self]
      have hinj : Function.Injective (fun k : ℤ => k * n) := fun a b hab =>
        mul_right_cancel₀ hn hab
      exact (Set.infinite_range_of_injective hinj).mono hsub (hprop 0)
    refine ⟨hinf, ?_⟩
    constructor
    · -- PreservesAxis → relIndex ≠ 0
      rintro ⟨D, hD⟩
      have hD_nonneg : 0 ≤ D := by
        obtain ⟨m, hm⟩ := hD 1 H.one_mem 0
        exact dist_nonneg.trans hm
      obtain ⟨N, hN⟩ := hwpd (2 * D)
      have hB_fin : {d : ℤ | dist x (g ^ d • x) ≤ 2 * D + dist x (g ^ N • x)}.Finite :=
        hprop (2 * D + dist x (g ^ N • x))
      let K : Subgroup H := (Subgroup.zpowers g).subgroupOf H
      change K.index ≠ 0
      -- For each h ∈ H, choose m0, m1 with dist (h • x) (g^m0 • x) ≤ D and dist (h • g^N • x) (g^m1 • x) ≤ D
      have hpair : ∀ h : H, ∃ m0 m1 : ℤ,
          dist ((h : G) • x) (g ^ m0 • x) ≤ D ∧
          dist ((h : G) • g ^ N • x) (g ^ m1 • x) ≤ D ∧
          m1 - m0 ∈ {d : ℤ | dist x (g ^ d • x) ≤ 2 * D + dist x (g ^ N • x)} := by
        intro h
        obtain ⟨m0, hm0⟩ := hD h.1 h.2 0
        simp only [zpow_zero, one_smul] at hm0
        obtain ⟨m1, hm1⟩ := hD h.1 h.2 N
        simp only [zpow_natCast] at hm1
        refine ⟨m0, m1, hm0, hm1, ?_⟩
        change dist x (g ^ (m1 - m0) • x) ≤ 2 * D + dist x (g ^ N • x)
        calc dist x (g ^ (m1 - m0) • x)
            = dist (g ^ m0 • x) (g ^ m0 • (g ^ (m1 - m0) • x)) := (dist_smul (g ^ m0) _ _).symm
          _ = dist (g ^ m0 • x) (g ^ m1 • x) := by rw [← mul_smul, ← zpow_add]; simp
          _ ≤ dist (g ^ m0 • x) (h.1 • x) + dist (h.1 • x) (g ^ m1 • x) := dist_triangle _ _ _
          _ ≤ dist (g ^ m0 • x) (h.1 • x) +
                (dist (h.1 • x) (h.1 • g ^ N • x) + dist (h.1 • g ^ N • x) (g ^ m1 • x)) := by
                gcongr; exact dist_triangle _ _ _
          _ = dist (h.1 • x) (g ^ m0 • x) + dist x (g ^ N • x) +
                dist (h.1 • g ^ N • x) (g ^ m1 • x) := by
                rw [dist_comm (g ^ m0 • x), dist_smul h.1]; ring
          _ ≤ D + dist x (g ^ N • x) + D := by linarith
          _ = 2 * D + dist x (g ^ N • x) := by ring
      choose m0 m1 hm0 hm1 hdiff using hpair
      let α : H → H := fun h => ⟨g ^ (-m0 h) * h.1, H.mul_mem (H.zpow_mem hg _) h.2⟩
      let S : Set G := {a : G | dist x (a • x) ≤ 2 * D ∧ dist (g ^ N • x) (a • g ^ N • x) ≤ 2 * D}
      let f : H → {d : ℤ | dist x (g ^ d • x) ≤ 2 * D + dist x (g ^ N • x)} :=
        fun h => ⟨m1 h - m0 h, hdiff h⟩
      -- Map each h to its coset in H ⧸ K; show the image is finite by picking one rep per fiber of f
      letI : Fintype {d : ℤ | dist x (g ^ d • x) ≤ 2 * D + dist x (g ^ N • x)} := hB_fin.fintype
      letI : Fintype S := hN.fintype
      let goodD := {d : {d : ℤ | dist x (g ^ d • x) ≤ 2 * D + dist x (g ^ N • x)} // ∃ h : H, f h = d}
      choose rep hrep using fun d : goodD => d.2
      have hαx : ∀ t : H, dist x ((α t).1 • x) ≤ D := by
        intro t
        calc dist x ((g ^ (-m0 t) * t.1) • x)
            = dist (g ^ m0 t • x) (g ^ m0 t • ((g ^ (-m0 t) * t.1) • x)) := (dist_smul (g ^ m0 t) _ _).symm
          _ = dist (g ^ m0 t • x) (t.1 • x) := by
              rw [← mul_smul, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
          _ = dist (t.1 • x) (g ^ m0 t • x) := dist_comm _ _
          _ ≤ D := hm0 t
      have hαN : ∀ t : H, dist (g ^ (m1 t - m0 t) • x) ((α t).1 • g ^ N • x) ≤ D := by
        intro t
        calc dist (g ^ (m1 t - m0 t) • x) ((g ^ (-m0 t) * t.1) • g ^ N • x)
            = dist (g ^ m0 t • (g ^ (m1 t - m0 t) • x)) (g ^ m0 t • ((g ^ (-m0 t) * t.1) • g ^ N • x)) :=
                (dist_smul (g ^ m0 t) _ _).symm
          _ = dist (g ^ m1 t • x) (t.1 • g ^ N • x) := by
              rw [← mul_smul, ← zpow_add, add_sub_cancel, ← mul_smul, ← mul_assoc, ← zpow_add,
                add_neg_cancel, zpow_zero, one_mul]
          _ = dist (t.1 • g ^ N • x) (g ^ m1 t • x) := dist_comm _ _
          _ ≤ D := hm1 t
      haveI : Finite (H ⧸ K) := by
        classical
        let ψ : goodD × S → H ⧸ K := fun ⟨d, s⟩ =>
          if hs : ((α (rep d)).1 * s.1)⁻¹ ∈ H then
            QuotientGroup.mk ⟨((α (rep d)).1 * s.1)⁻¹, hs⟩
          else
            QuotientGroup.mk 1
        refine Finite.of_surjective ψ fun q => ?_
        refine Quotient.inductionOn q fun h => ?_
        let h' : H := h⁻¹
        let d : goodD := ⟨f h', ⟨h', rfl⟩⟩
        let r : H := rep d
        let s : G := (α r).1⁻¹ * (α h').1
        have hs_mem : s ∈ S := by
          refine ⟨?_, ?_⟩
          · calc dist x (((α r).1⁻¹ * (α h').1) • x)
                = dist ((α r).1 • x) ((α h').1 • x) := by
                    rw [← dist_smul (α r).1, ← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
              _ ≤ dist ((α r).1 • x) x + dist x ((α h').1 • x) := dist_triangle _ _ _
              _ ≤ D + D := by rw [dist_comm ((α r).1 • x)]; linarith [hαx r, hαx h']
              _ = 2 * D := by ring
          · have hmd : m1 h' - m0 h' = m1 r - m0 r := congrArg Subtype.val (hrep d).symm
            have heq_s : (α r).1 • (((α r).1⁻¹ * (α h').1) • g ^ N • x) = (α h').1 • g ^ N • x := by
              rw [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
            calc dist (g ^ N • x) (((α r).1⁻¹ * (α h').1) • g ^ N • x)
                = dist ((α r).1 • g ^ N • x) ((α h').1 • g ^ N • x) := by
                    rw [← dist_smul (α r).1, heq_s]
              _ ≤ dist ((α r).1 • g ^ N • x) (g ^ (m1 r - m0 r) • x) +
                    dist (g ^ (m1 r - m0 r) • x) ((α h').1 • g ^ N • x) := dist_triangle _ _ _
              _ ≤ D + D := by
                    have h1 : dist ((α r).1 • g ^ N • x) (g ^ (m1 r - m0 r) • x) ≤ D := by
                      rw [dist_comm]; exact hαN r
                    have h2 : dist (g ^ (m1 r - m0 r) • x) ((α h').1 • g ^ N • x) ≤ D := by
                      rw [← hmd]; exact hαN h'
                    linarith
              _ = 2 * D := by ring
        refine ⟨⟨d, ⟨s, hs_mem⟩⟩, ?_⟩
        have hs_eq : (α r).1 * s = (α h').1 := by simp [s]
        have hsH : ((α (rep d)).1 * s)⁻¹ ∈ H := by rw [hs_eq]; exact H.inv_mem (α h').2
        dsimp only [ψ]
        rw [dif_pos hsH]
        apply QuotientGroup.eq.mpr
        change (((α r).1 * s)⁻¹)⁻¹ * h.1 ∈ Subgroup.zpowers g
        rw [inv_inv, hs_eq]
        change (g ^ (-m0 h') * h.1⁻¹) * h.1 ∈ Subgroup.zpowers g
        simp [Subgroup.zpow_mem_zpowers]
      exact Subgroup.index_ne_zero_of_finite
    · -- relIndex ≠ 0 → PreservesAxis
      intro hidx
      let K : Subgroup H := (Subgroup.zpowers g).subgroupOf H
      have : Finite (H ⧸ K) := Nat.finite_of_card_ne_zero hidx
      letI : Fintype (H ⧸ K) := Fintype.ofFinite _
      letI : Nonempty (H ⧸ K) := ⟨QuotientGroup.mk 1⟩
      let rep : H ⧸ K → H := fun q => Quotient.out q
      let D : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun q : H ⧸ K => dist ((rep q).1 • x) x)
      refine ⟨D, fun h hh n => ?_⟩
      let t : H := ⟨h * g ^ n, H.mul_mem hh (H.zpow_mem hg n)⟩
      let q : H ⧸ K := QuotientGroup.mk t⁻¹
      have hrel : (rep q)⁻¹ * t⁻¹ ∈ K := by
        have hq : QuotientGroup.mk (s := K) (rep q) = QuotientGroup.mk t⁻¹ := Quotient.out_eq q
        exact QuotientGroup.eq.mp hq
      have hmem : t * rep q ∈ K := by
        have := K.inv_mem hrel
        simpa [mul_inv_rev] using this
      obtain ⟨m, hm⟩ := hmem
      refine ⟨m, ?_⟩
      have heq : h * g ^ n * (rep q).1 = g ^ m := hm.symm
      have hstep : h * g ^ n = g ^ m * (rep q).1⁻¹ := by
        have := congrArg (· * (rep q).1⁻¹) heq
        simpa [mul_assoc] using this
      calc dist (h • g ^ n • x) (g ^ m • x)
          = dist ((h * g ^ n) • x) (g ^ m • x) := by rw [mul_smul]
        _ = dist ((g ^ m * (rep q).1⁻¹) • x) (g ^ m • x) := by rw [hstep]
        _ = dist ((rep q).1⁻¹ • x) x := by rw [mul_smul, dist_smul (g ^ m)]
        _ = dist x ((rep q).1 • x) := by
            rw [← dist_smul (rep q).1, ← mul_smul, mul_inv_cancel, one_smul]
        _ = dist ((rep q).1 • x) x := dist_comm _ _
        _ ≤ D := Finset.le_sup' (f := fun q : H ⧸ K => dist ((rep q).1 • x) x) (Finset.mem_univ q)
  · -- (2) SL₂(ℤ) stabilizer of ![1, 0]
    intro M
    have hT_zpow : ∀ n : ℤ, ((ModularGroup.T ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) = !![1, n; 0, 1] := by
      intro n
      have hT_nat : ∀ k : ℕ, ((ModularGroup.T ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) = !![1, (k : ℤ); 0, 1] := by
        intro k
        induction k with
        | zero =>
          ext i j; fin_cases i <;> fin_cases j <;> simp
        | succ k ih =>
          rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
          change !![1, (k : ℤ); 0, 1] * !![1, 1; 0, 1] = !![1, ((k + 1 : ℕ) : ℤ); 0, 1]
          rw [Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
      cases n with
      | ofNat k => exact (by simpa using hT_nat k)
      | negSucc k =>
        rw [zpow_negSucc]
        have hmul : (!![1, -((k + 1 : ℕ) : ℤ); 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) *
            ((ModularGroup.T ^ (k + 1) : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
              Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
          rw [hT_nat (k + 1), Matrix.mul_fin_two]
          ext i j; fin_cases i <;> fin_cases j <;> simp
        have := congrArg (· * ((ModularGroup.T ^ (k + 1))⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).val) hmul
        simp only [mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, mul_one, one_mul] at this
        have hneg : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := rfl
        rw [← hneg]; exact this.symm
    constructor
    · intro h
      have hdet : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 := by
        have := M.2; rw [Matrix.det_fin_two] at this; exact this
      rcases h with hp | hm
      · have ha : M.val 0 0 = 1 := by
          have := congrFun hp 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
        have hc : M.val 1 0 = 0 := by
          have := congrFun hp 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
        have hd : M.val 1 1 = 1 := by rw [ha, hc] at hdet; linarith
        refine ⟨M.val 0 1, Or.inl ?_⟩
        apply Subtype.ext; rw [hT_zpow]
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc, hd]
      · have ha : M.val 0 0 = -1 := by
          have := congrFun hm 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
        have hc : M.val 1 0 = 0 := by
          have := congrFun hm 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
        have hd : M.val 1 1 = -1 := by rw [ha, hc] at hdet; linarith
        refine ⟨-M.val 0 1, Or.inr ?_⟩
        apply Subtype.ext; change M.val = -((ModularGroup.T ^ (-M.val 0 1) : _) : _)
        rw [hT_zpow]
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc, hd]
    · rintro ⟨n, rfl | rfl⟩
      · left; rw [hT_zpow]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · right; change (-(ModularGroup.T ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ).val).mulVec ![1, 0] = _
        rw [hT_zpow]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · -- (3) T^n ≠ 1
    intro n hn h1
    have hT_zpow : ∀ n : ℤ, ((ModularGroup.T ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) = !![1, n; 0, 1] := by
      intro n
      have hT_nat : ∀ k : ℕ, ((ModularGroup.T ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) = !![1, (k : ℤ); 0, 1] := by
        intro k
        induction k with
        | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
        | succ k ih =>
          rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
          change !![1, (k : ℤ); 0, 1] * !![1, 1; 0, 1] = !![1, ((k + 1 : ℕ) : ℤ); 0, 1]
          rw [Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
      cases n with
      | ofNat k => exact (by simpa using hT_nat k)
      | negSucc k =>
        rw [zpow_negSucc]
        have hmul : (!![1, -((k + 1 : ℕ) : ℤ); 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) *
            ((ModularGroup.T ^ (k + 1) : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
              Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
          rw [hT_nat (k + 1), Matrix.mul_fin_two]
          ext i j; fin_cases i <;> fin_cases j <;> simp
        have := congrArg (· * ((ModularGroup.T ^ (k + 1))⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).val) hmul
        simp only [mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, mul_one, one_mul] at this
        have hneg : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := rfl
        rw [← hneg]; exact this.symm
    have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℤ => M.val 0 1) h1
    rw [hT_zpow] at this
    exact hn (by simpa using this)
