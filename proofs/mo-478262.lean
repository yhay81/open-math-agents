import OMAStatements.S_mo_478262
import Mathlib

open OMA.S_mo_478262

theorem OMA.solution : type_of% @OMA.S_mo_478262.main := by
  have hpart1 : ∀ (K : Type) [Field K] (n : ℕ)
      (G : Fin n → Type) (V : Fin n → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
      (ρ : ∀ i, G i → V i →ₗ[K] V i)
      (φ : ∀ i, V i →ₗ[K] K),
      (∀ i, φ i ≠ 0) →
      (∀ i, ∀ ψ : V i →ₗ[K] K, (∀ g v, ψ (ρ i g v) = ψ v) → ∃ c : K, ψ = c • φ i) →
      (∀ Φ : MultilinearMap K V K,
        (∀ i (g : G i) (v : ∀ j, V j), Φ (Function.update v i (ρ i g (v i))) = Φ v) →
        ∃! c : K, ∀ v : ∀ i, V i, Φ v = c * ∏ i : Fin n, φ i (v i)) := by
    classical
    intro K _ n G V _ _ ρ φ hφ_ne hmult Φ hΦ_inv
    have hex_e : ∀ i : Fin n, ∃ x : V i, φ i x = 1 := by
      intro i
      have hx : ∃ y : V i, φ i y ≠ 0 := by
        by_contra h
        push_neg at h
        exact hφ_ne i (LinearMap.ext h)
      obtain ⟨y, hy⟩ := hx
      exact ⟨(φ i y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩
    choose e he using hex_e
    let c : K := Φ e
    have hprod_e : ∏ i : Fin n, φ i (e i) = 1 :=
      Finset.prod_eq_one fun i _ => he i
    have hstep : ∀ (k : ℕ) (v : ∀ i, V i), (∀ i : Fin n, k ≤ i.val → v i = e i) →
        Φ v = c * ∏ i : Fin n, φ i (v i) := by
      intro k
      induction k with
      | zero =>
        intro v hv
        have hve : v = e := funext fun i => hv i (Nat.zero_le _)
        rw [hve, hprod_e, mul_one]
      | succ k ih =>
        intro v hv
        by_cases hk : k < n
        · let i₀ : Fin n := ⟨k, hk⟩
          let w : ∀ i, V i := Function.update v i₀ (e i₀)
          have hw_eq : ∀ i : Fin n, k ≤ i.val → w i = e i := by
            intro i hi
            by_cases hki : i = i₀
            · subst hki; simp [w]
            · have hgt : k + 1 ≤ i.val := by
                have hne : i.val ≠ k := fun h => hki (Fin.ext h)
                omega
              simp [w, hki, hv i hgt]
          have hΦw : Φ w = c * ∏ i : Fin n, φ i (w i) := ih w hw_eq
          let ψ : V i₀ →ₗ[K] K :=
            { toFun := fun u => Φ (Function.update w i₀ u)
              map_add' := fun u₁ u₂ => Φ.map_update_add w i₀ u₁ u₂
              map_smul' := fun a u => by
                simpa only [RingHom.id_apply] using Φ.map_update_smul w i₀ a u }
          have hψ_inv : ∀ (g : G i₀) (u : V i₀), ψ (ρ i₀ g u) = ψ u := by
            intro g u
            have h := hΦ_inv i₀ g (Function.update w i₀ u)
            simpa [ψ, Function.update_idem, Function.update_self] using h
          obtain ⟨a, ha⟩ := hmult i₀ ψ hψ_inv
          have ha_val : a = Φ w := by
            have h1 := congr_arg (fun f : V i₀ →ₗ[K] K => f (e i₀)) ha
            simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
              he i₀, mul_one] at h1
            have hw0 : Function.update w i₀ (e i₀) = w := by
              funext i; by_cases hi : i = i₀
              · subst hi; simp [w]
              · simp [hi]
            rw [hw0] at h1
            exact h1.symm
          have hΦv : Φ v = ψ (v i₀) := by
            change Φ v = Φ (Function.update w i₀ (v i₀))
            congr 1; funext i
            by_cases hi : i = i₀
            · subst hi; simp
            · simp [w, hi]
          have hprod_split : ∏ i : Fin n, φ i (v i) =
              φ i₀ (v i₀) * ∏ i ∈ Finset.univ.erase i₀, φ i (v i) :=
            (Finset.mul_prod_erase Finset.univ (fun i => φ i (v i)) (Finset.mem_univ i₀)).symm
          have hprod_w : ∏ i : Fin n, φ i (w i) =
              ∏ i ∈ Finset.univ.erase i₀, φ i (v i) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun i => φ i (w i)) (Finset.mem_univ i₀)]
            have h1 : φ i₀ (w i₀) = 1 := by simp [w, he i₀]
            rw [h1, one_mul]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp [w, hne]
          rw [hΦv, ha, LinearMap.smul_apply, smul_eq_mul, ha_val, hΦw, hprod_w, hprod_split]
          ring
        · exact ih v fun i hi => hv i (by omega)
    refine ⟨c, fun v => hstep n v fun i hi => (by omega : False).elim, ?_⟩
    intro c' hc'
    have h1 := hc' e
    rw [hprod_e, mul_one] at h1
    exact h1.symm
  refine ⟨hpart1, ?_⟩
  intro K _ n G V _ _ ρ φ hφ_ne hmult I P hI hP hP_ne
  obtain ⟨cI, hcI, _⟩ := hpart1 K n G V ρ φ hφ_ne hmult I hI
  obtain ⟨cP, hcP, _⟩ := hpart1 K n G V ρ φ hφ_ne hmult P hP
  have hcP_ne : cP ≠ 0 := by
    intro h0
    apply hP_ne
    ext v
    rw [hcP v, h0, zero_mul]
    rfl
  refine ⟨cI / cP, fun v => ?_, ?_⟩
  · rw [hcI v, hcP v]; field_simp [hcP_ne]
  · intro lam hlam
    have hv_ex : ∃ v : ∀ i, V i, P v ≠ 0 := by
      by_contra h
      push_neg at h
      exact hP_ne (MultilinearMap.ext h)
    obtain ⟨v, hv⟩ := hv_ex
    have h1 := hlam v
    rw [hcI v, hcP v] at h1
    have h2 : cP * ∏ i : Fin n, φ i (v i) ≠ 0 := by rwa [← hcP v]
    have hmul : lam * (cP * ∏ i : Fin n, φ i (v i)) = cI * ∏ i : Fin n, φ i (v i) := h1.symm
    have hprod_ne : ∏ i : Fin n, φ i (v i) ≠ 0 := right_ne_zero_of_mul h2
    have hlam_c : lam * cP = cI := mul_right_cancel₀ hprod_ne (by linear_combination hmul)
    exact eq_div_of_mul_eq hcP_ne hlam_c
