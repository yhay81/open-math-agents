import OMAStatements.S_mo_373819
import Mathlib

open OMA.S_mo_373819

theorem OMA.solution : type_of% @OMA.S_mo_373819.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K A _ _ _ σ dA ⟨hss, hdd, hds, hleib⟩ z hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q r
      apply Prod.ext
      · change p.1 * q.1 * r.1 = p.1 * (q.1 * r.1); ring
      · change p.1 * q.1 * r.2 + (p.1 * q.2 + p.2 * σ q.1) * σ r.1 =
          p.1 * (q.1 * r.2 + q.2 * σ r.1) + p.2 * σ (q.1 * r.1)
        rw [map_mul]; ring
    · intro p
      exact ⟨Prod.ext (one_mul _) (by simp [extMul]),
        Prod.ext (mul_one _) (by simp [extMul])⟩
    · intro p
      exact Prod.ext (hss p.1) (by simp [extSig, hss p.2])
    · intro p q
      apply Prod.ext
      · change σ (p.1 * q.1) = σ p.1 * σ q.1; exact map_mul σ p.1 q.1
      · change -σ (p.1 * q.2 + p.2 * σ q.1) = σ p.1 * (-σ q.2) + (-σ p.2) * σ (σ q.1)
        rw [map_add, map_mul, map_mul, hss q.1]; ring
    · intro p
      apply Prod.ext
      · change dA (σ p.1) + σ (-σ p.2) * z = -σ (dA p.1 + σ p.2 * z)
        rw [hds p.1, map_neg, hss p.2, map_add, map_mul, hss p.2, hz]; ring
      · change dA (-σ p.2) = -(-σ (dA p.2))
        rw [map_neg, hds p.2, neg_neg]
    · intro p q
      apply Prod.ext
      · change dA (p.1 * q.1) + σ (p.1 * q.2 + p.2 * σ q.1) * z =
          (dA p.1 + σ p.2 * z) * q.1 + σ p.1 * (dA q.1 + σ q.2 * z)
        rw [hleib p.1 q.1, map_add, map_mul, map_mul, hss q.1]; ring
      · change dA (p.1 * q.2 + p.2 * σ q.1) =
          (dA p.1 + σ p.2 * z) * q.2 + dA p.2 * σ q.1 +
          (σ p.1 * dA q.2 + (-σ p.2) * σ (dA q.1 + σ q.2 * z))
        rw [map_add, hleib p.1 q.2, hleib p.2 (σ q.1), hds q.1, map_add, map_mul, hss q.2, hz]
        ring
    · apply Prod.ext
      · change dA 0 + σ 1 * z = z; simp
      · change dA 1 = 0
        have h1 := hleib 1 1
        simp only [mul_one, one_mul, map_one] at h1
        have h2 := congrArg (fun x => x - dA 1) h1
        simp at h2
        exact h2.symm
    · constructor
      · intro hsq
        have h := congrArg Prod.fst (hsq (0, 1))
        change dA (dA 0 + σ 1 * z) + σ (dA 1) * z = 0 at h
        have hd1 : dA 1 = 0 := by
          have h1 := hleib 1 1
          simp only [mul_one, one_mul, map_one] at h1
          have h2 := congrArg (fun x => x - dA 1) h1
          simp at h2
          exact h2.symm
        simpa [hd1] using h
      · intro hdz p
        apply Prod.ext
        · change dA (dA p.1 + σ p.2 * z) + σ (dA p.2) * z = 0
          rw [map_add, hdd p.1, hleib (σ p.2) z, hds p.2, hdz]
          simp only [mul_zero, add_zero, zero_add]
          ring
        · change dA (dA p.2) = 0; exact hdd p.2
  · intro K A B _ _ _ _ _ σA dA σB dB z f hdA_leib hfσ hfd hdB_leib
    have hdA1 : dA 1 = 0 := by
      have h1 := hdA_leib 1 1
      simp only [mul_one, one_mul, map_one] at h1
      have h2 := congrArg (fun x => x - dA 1) h1
      simp at h2
      exact h2.symm
    let mkMap : B → (A × A →ₗ[K] B) := fun b =>
      { toFun := fun p => f p.1 + f p.2 * b
        map_add' := fun p q => by simp [map_add]; ring
        map_smul' := fun r p => by simp [map_smul, Algebra.smul_mul_assoc] }
    let fwd : {g : A × A →ₗ[K] B // (∀ a, g (a, 0) = f a) ∧
          (∀ p q, g (extMul σA p q) = g p * g q) ∧
          (∀ p, g (extSig σA p) = σB (g p)) ∧
          (∀ p, dB (g p) = g (extDiff σA dA z p))} →
        {b : B // σB b = -b ∧ dB b = f z ∧ b * b = 0 ∧ ∀ a : A, b * f a = f (σA a) * b} :=
      fun x =>
        ⟨x.1 (0, 1),
          ⟨by
             have h := x.2.2.2.1 (0, 1)
             simp only [extSig, LinearMap.coe_mk, AddHom.coe_mk, map_zero, map_one] at h
             have hneg : ((0 : A), (-1 : A)) = -((0 : A), (1 : A)) := by ext <;> simp
             rw [hneg, map_neg] at h
             exact h.symm,
           by
             have h := x.2.2.2.2 (0, 1)
             have hx : extDiff σA dA z (0, 1) = (z, 0) :=
               Prod.ext (by simp [extDiff]) (by simpa [extDiff] using hdA1)
             rw [hx, x.2.1 z] at h; exact h,
           by
             have h := x.2.2.1 (0, 1) (0, 1)
             have hz : extMul σA (0, 1) (0, 1) = (0, 0) := by simp [extMul]
             rw [hz] at h
             change x.1 0 = x.1 (0, 1) * x.1 (0, 1) at h
             rw [map_zero] at h
             exact h.symm,
           fun a => by
             have h1 := x.2.2.1 (0, 1) (a, 0)
             have h2 := x.2.2.1 (σA a, 0) (0, 1)
             have heq : extMul σA (0, 1) (a, 0) = extMul σA (σA a, 0) (0, 1) := by
               simp [extMul]
             rw [heq] at h1
             rw [x.2.1 a] at h1
             rw [x.2.1 (σA a)] at h2
             exact h1.symm.trans h2⟩⟩
    let bwd : {b : B // σB b = -b ∧ dB b = f z ∧ b * b = 0 ∧ ∀ a : A, b * f a = f (σA a) * b} →
        {g : A × A →ₗ[K] B // (∀ a, g (a, 0) = f a) ∧
          (∀ p q, g (extMul σA p q) = g p * g q) ∧
          (∀ p, g (extSig σA p) = σB (g p)) ∧
          (∀ p, dB (g p) = g (extDiff σA dA z p))} :=
      fun y =>
        ⟨mkMap y.1,
         ⟨fun a => by change f a + f 0 * y.1 = f a; simp,
          fun p q => by
            change f (p.1 * q.1) + f (p.1 * q.2 + p.2 * σA q.1) * y.1 =
              (f p.1 + f p.2 * y.1) * (f q.1 + f q.2 * y.1)
            rw [map_mul, map_add, map_mul, map_mul]
            have hbc : y.1 * f q.1 = f (σA q.1) * y.1 := y.2.2.2.2 q.1
            calc f p.1 * f q.1 + (f p.1 * f q.2 + f p.2 * f (σA q.1)) * y.1
                = f p.1 * f q.1 + f p.1 * f q.2 * y.1 + f p.2 * (f (σA q.1) * y.1) +
                  f p.2 * f q.2 * (y.1 * y.1) := by
                    rw [y.2.2.2.1, mul_zero, add_zero]; ring
              _ = f p.1 * f q.1 + f p.1 * f q.2 * y.1 + f p.2 * (y.1 * f q.1) +
                  f p.2 * f q.2 * (y.1 * y.1) := by rw [← hbc]
              _ = (f p.1 + f p.2 * y.1) * (f q.1 + f q.2 * y.1) := by ring,
          fun p => by
            change f (σA p.1) + f (-σA p.2) * y.1 = σB (f p.1 + f p.2 * y.1)
            rw [map_neg, map_add, map_mul, hfσ p.1, hfσ p.2, y.2.1]
            ring,
          fun p => by
            change dB (f p.1 + f p.2 * y.1) = f (dA p.1 + σA p.2 * z) + f (dA p.2) * y.1
            rw [map_add, hdB_leib, hfd p.1, hfd p.2, y.2.2.1, hfσ p.2, map_add, map_mul]
            ring⟩⟩
    refine ⟨{
      toFun := fwd
      invFun := bwd
      left_inv := fun x => Subtype.ext (LinearMap.ext fun ⟨a, b⟩ => by
        have hdecomp : (a, b) = (a, 0) + extMul σA (b, 0) (0, 1) := by
          simp [extMul]
        change f a + f b * x.1 (0, 1) = x.1 (a, b)
        conv_rhs => rw [hdecomp]
        rw [map_add, x.2.2.1, x.2.1 a, x.2.1 b])
      right_inv := fun y => Subtype.ext (by
        change f 0 + f 1 * y.1 = y.1
        simp) }⟩
  · intro K A B C _ _ _ _ _ _ _ dA dB dC z hdz hddB p f c₀ hpsurj hpd hfd hcd hacyc
    obtain ⟨b₀, hb₀⟩ := hpsurj c₀
    have hker : p (dB b₀ - f z) = 0 := by
      rw [map_sub, ← hpd b₀, hb₀, hcd, sub_self]
    have hcyc : dB (dB b₀ - f z) = 0 := by
      rw [map_sub, hddB b₀, hfd z, hdz, map_zero, sub_self]
    obtain ⟨y, hyker, hyd⟩ := hacyc (dB b₀ - f z) hker hcyc
    refine ⟨b₀ - y, ?_, ?_⟩
    · rw [map_sub, hb₀, hyker, sub_zero]
    · rw [map_sub, hyd]; ring
  · intro K A G _ _ _ _ σ dA ρ z hρσ hρd hρz γ p q
    refine ⟨rfl, ?_, ?_⟩
    · apply Prod.ext
      · change ρ γ p.1 * ρ γ q.1 = ρ γ (p.1 * q.1); exact (map_mul _ _ _).symm
      · change ρ γ p.1 * ρ γ q.2 + ρ γ p.2 * σ (ρ γ q.1) =
          ρ γ (p.1 * q.2 + p.2 * σ q.1)
        rw [map_add, map_mul, map_mul, hρσ]
    · apply Prod.ext
      · change dA (ρ γ p.1) + σ (ρ γ p.2) * z = ρ γ (dA p.1 + σ p.2 * z)
        rw [map_add, map_mul, hρd, hρσ, hρz]
      · change dA (ρ γ p.2) = ρ γ (dA p.2)
        exact (hρd γ p.2).symm