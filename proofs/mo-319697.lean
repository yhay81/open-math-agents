import OMAStatements.S_mo_319697
import Mathlib

open OMA.S_mo_319697

theorem OMA.solution : type_of% @OMA.S_mo_319697.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n y
    refine ⟨by simp [stdAlpha], fun v => by simp [stdSymp], fun u hu => ?_⟩
    apply Prod.ext
    · funext i
      have h := hu (0, Pi.single i 1)
      simp only [stdSymp, Pi.zero_apply, zero_mul, sub_zero] at h
      rw [Finset.sum_eq_single i] at h
      · simpa using h
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · funext i
      have h := hu (Pi.single i 1, 0)
      simp only [stdSymp, Pi.zero_apply, mul_zero, zero_sub, Finset.sum_neg_distrib,
        neg_eq_zero] at h
      rw [Finset.sum_eq_single i] at h
      · simpa using h
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro n L hiso
    let J : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
      { toFun := fun u => (-u.2, u.1)
        map_add' := fun u v => Prod.ext (by ext i; simp; ring) (by ext i; simp)
        map_smul' := fun c u => Prod.ext (by ext i; simp) (by ext i; simp) }
    have hdot : ∀ u v : (Fin n → ℝ) × (Fin n → ℝ),
        (∑ i : Fin n, (J u).1 i * v.1 i + ∑ i : Fin n, (J u).2 i * v.2 i) = stdSymp u v := by
      intro u v
      simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, stdSymp,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hdisj : Disjoint (L.map J) L := by
      rw [Submodule.disjoint_def]
      rintro x ⟨u, hu, rfl⟩ hxL
      have h0 : stdSymp u (J u) = 0 := hiso u hu (J u) hxL
      have hsum : ∑ i : Fin n, ((u.1 i) ^ 2 + (u.2 i) ^ 2) = 0 := by
        simp only [stdSymp, J, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply] at h0
        convert h0 using 1
        apply Finset.sum_congr rfl; intro i _; ring
      have hterm : ∀ i : Fin n, (u.1 i) ^ 2 + (u.2 i) ^ 2 = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp hsum i (Finset.mem_univ i)
      have hu0 : u = 0 := by
        apply Prod.ext
        · funext i; change u.1 i = 0; nlinarith [hterm i]
        · funext i; change u.2 i = 0; nlinarith [hterm i]
      rw [hu0, map_zero]
    have hJinj : Function.Injective J := by
      intro u v huv
      have h1 : -u.2 = -v.2 := congrArg Prod.fst huv
      have h2 : u.1 = v.1 := congrArg Prod.snd huv
      exact Prod.ext h2 (neg_injective h1)
    have hdim_map : Module.finrank ℝ (L.map J) = Module.finrank ℝ L := by
      have hr : L.map J = LinearMap.range (J.comp L.subtype) := by
        ext x; simp [LinearMap.mem_range, Submodule.mem_map]
      rw [hr]
      exact (LinearEquiv.ofInjective (J.comp L.subtype)
        (hJinj.comp Subtype.val_injective)).finrank_eq.symm
    have hsup : Module.finrank ℝ (L.map J ⊔ L : Submodule ℝ _) =
        Module.finrank ℝ (L.map J) + Module.finrank ℝ L := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (L.map J) L
      rw [hdisj.eq_bot, finrank_bot, add_zero] at h
      exact h
    have hle : Module.finrank ℝ (L.map J ⊔ L : Submodule ℝ _) ≤
        Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
      Submodule.finrank_le _
    have htot : Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) = 2 * n := by
      rw [Module.finrank_prod, Module.finrank_fin_fun]; ring
    omega
  · intro A _ D ⟨e, he, hde⟩ z hz
    refine ⟨e * z, ?_⟩
    rw [D.leibniz_odd e he z, hde, hz, one_mul, mul_zero, sub_zero]
  · intro A B _ _ _ D ⟨e, he, hde⟩ ⟨eqv⟩
    have hsub : Subsingleton (Quotient (dgaSetoid D)) := by
      constructor
      intro q1 q2
      refine Quotient.inductionOn₂ q1 q2 fun x y => Quotient.sound ?_
      refine ⟨e * (x.1 - y.1), ?_⟩
      rw [D.leibniz_odd e he, hde, map_sub, x.2, y.2, sub_self, mul_zero, one_mul, sub_zero]
    haveI : Subsingleton B := eqv.symm.injective.subsingleton
    exact false_of_nontrivial_of_subsingleton B
