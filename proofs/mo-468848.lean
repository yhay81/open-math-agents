import OMAStatements.S_mo_468848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468848.main := by
  dsimp only
  set x : MvPolynomial (Fin 3) ℂ := OMA.S_mo_468848.x
  set s : MvPolynomial (Fin 3) ℂ := OMA.S_mo_468848.s
  set u : MvPolynomial (Fin 3) ℂ := OMA.S_mo_468848.u
  set I : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {x, s ^ 2 * u}
  set I₁ : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {x, s ^ 2}
  set I₂ : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {x, u}
  have hmem_I1 : ∀ f : MvPolynomial (Fin 3) ℂ, f ∈ I₁ ↔ ∃ a b, f = a * x + b * s ^ 2 := fun f ↦
    Ideal.mem_span_pair.trans ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩
  have hmem_I2 : ∀ f : MvPolynomial (Fin 3) ℂ, f ∈ I₂ ↔ ∃ a b, f = a * x + b * u := fun f ↦
    Ideal.mem_span_pair.trans ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩
  have hmem_I : ∀ f : MvPolynomial (Fin 3) ℂ, f ∈ I ↔ ∃ a b, f = a * x + b * (s ^ 2 * u) := fun f ↦
    Ideal.mem_span_pair.trans ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩
  -- Useful evaluation map killing x: projects ℂ[x,s,u] → ℂ[s,u]
  let evX : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval (fun i : Fin 3 ↦ if i = 0 then 0 else if i = 1 then MvPolynomial.X 0 else MvPolynomial.X 1)
  have hevX_ker : ∀ f : MvPolynomial (Fin 3) ℂ, evX f = 0 ↔ f ∈ Ideal.span {x} := by
    intro f
    constructor
    · intro h0
      have hdecomp : ∀ p : MvPolynomial (Fin 3) ℂ, ∃ q : MvPolynomial (Fin 3) ℂ,
          p - MvPolynomial.aeval (fun i : Fin 3 ↦ if i = 0 then (0 : MvPolynomial (Fin 3) ℂ) else MvPolynomial.X i) p = q * x := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c => exact ⟨0, by simp⟩
        | add p₁ p₂ h₁ h₂ =>
          rcases h₁ with ⟨q₁, hq₁⟩; rcases h₂ with ⟨q₂, hq₂⟩
          refine ⟨q₁ + q₂, ?_⟩
          rw [map_add]; linear_combination hq₁ + hq₂
        | mul_X p i ih =>
          rcases ih with ⟨q, hq⟩
          rw [map_mul, MvPolynomial.aeval_X]
          by_cases hi : i = 0
          · subst hi
            exact ⟨p, by simp [x, OMA.S_mo_468848.x]⟩
          · rw [if_neg hi]
            refine ⟨q * MvPolynomial.X i, ?_⟩
            linear_combination MvPolynomial.X i * hq
      rcases hdecomp f with ⟨q, hq⟩
      let emb : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
        MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then s else u)
      have hcomp : emb (evX f) = MvPolynomial.aeval (fun i : Fin 3 ↦ if i = 0 then (0 : MvPolynomial (Fin 3) ℂ) else MvPolynomial.X i) f := by
        have hhom : emb.comp evX = MvPolynomial.aeval (fun i : Fin 3 ↦ if i = 0 then (0 : MvPolynomial (Fin 3) ℂ) else MvPolynomial.X i) :=
          MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [evX, emb, s, u, OMA.S_mo_468848.s, OMA.S_mo_468848.u]
        exact AlgHom.congr_fun hhom f
      rw [h0, map_zero] at hcomp
      rw [← hcomp, sub_zero] at hq
      rw [Ideal.mem_span_singleton]
      exact ⟨q, by rw [hq, mul_comm]⟩
    · intro hx
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨q, rfl⟩
      simp [evX, x, OMA.S_mo_468848.x]
  -- Helper: s^2 ∣ evX b * u implies s^2 ∣ evX b (by coprimality of X 0 and X 1 in ℂ[X 0, X 1])
  have hs2_dvd_of_mul_u : ∀ p : MvPolynomial (Fin 2) ℂ,
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 ∣ p * MvPolynomial.X 1 →
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 ∣ p := by
    intro p hdvd
    rcases hdvd with ⟨q, hq⟩
    have hcoeff : ∀ m : Fin 2 →₀ ℕ, m 0 < 2 → p.coeff m = 0 := by
      intro m hm
      have h1 := congrArg (MvPolynomial.coeff (m + Finsupp.single 1 1)) hq
      have hlhs : (p * MvPolynomial.X 1).coeff (m + Finsupp.single 1 1) = p.coeff m := by
        rw [MvPolynomial.coeff_mul_X']
        simp
      have hrhs : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 * q).coeff (m + Finsupp.single 1 1) = 0 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) 1 by
          rw [MvPolynomial.X_pow_eq_monomial]]
        rw [MvPolynomial.coeff_monomial_mul']
        rw [if_neg]
        intro hle
        have := hle 0
        simp at this
        omega
      rw [hlhs, hrhs] at h1
      exact h1
    refine ⟨∑ m ∈ p.support, MvPolynomial.monomial (m - Finsupp.single 0 2) (p.coeff m), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hge : 2 ≤ m 0 := by
      by_contra hlt
      push Not at hlt
      exact (MvPolynomial.mem_support_iff.mp hm) (hcoeff m hlt)
    rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) 1 by
      rw [MvPolynomial.X_pow_eq_monomial]]
    rw [MvPolynomial.monomial_mul, one_mul]
    apply congrArg (fun k : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial k (p.coeff m))
    ext i
    fin_cases i
    · simp [Nat.add_sub_cancel' hge]
    · simp
  have hI_eq : I = I₁ ⊓ I₂ := by
    apply le_antisymm
    · refine le_inf ?_ ?_
      · rw [Ideal.span_le]; intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact Ideal.subset_span (by simp)
        · exact I₁.mul_mem_right u (Ideal.subset_span (by simp))
      · rw [Ideal.span_le]; intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact Ideal.subset_span (by simp)
        · exact I₂.mul_mem_left (s ^ 2) (Ideal.subset_span (by simp))
    · intro f ⟨hf1, hf2⟩
      change f ∈ I₁ at hf1
      change f ∈ I₂ at hf2
      rw [hmem_I1] at hf1
      rw [hmem_I2] at hf2
      rcases hf1 with ⟨a1, b1, h1⟩
      rcases hf2 with ⟨a2, b2, h2⟩
      have hev1 : evX f = evX b1 * (MvPolynomial.X 0) ^ 2 := by
        rw [h1]; simp [evX, x, s, OMA.S_mo_468848.x, OMA.S_mo_468848.s]
      have hev2 : evX f = evX b2 * MvPolynomial.X 1 := by
        rw [h2]; simp [evX, x, u, OMA.S_mo_468848.x, OMA.S_mo_468848.u]
      have hdvd : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 ∣ evX b2 * MvPolynomial.X 1 :=
        ⟨evX b1, by rw [← hev2, hev1, mul_comm]⟩
      rcases hs2_dvd_of_mul_u (evX b2) hdvd with ⟨q2, hq2⟩
      let emb : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
        MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then s else u)
      have hdiff_ker : evX (b2 - emb q2 * s ^ 2) = 0 := by
        have hev_emb : evX (emb q2) = q2 := by
          have hhom : evX.comp emb = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) :=
            MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [evX, emb, s, u, OMA.S_mo_468848.s, OMA.S_mo_468848.u]
          exact AlgHom.congr_fun hhom q2
        rw [map_sub, map_mul, hev_emb, hq2]
        simp [evX, s, OMA.S_mo_468848.s, mul_comm]
      have hker := (hevX_ker _).mp hdiff_ker
      rw [Ideal.mem_span_singleton] at hker
      rcases hker with ⟨r, hr⟩
      rw [hmem_I]
      refine ⟨a2 + r * u, emb q2, ?_⟩
      linear_combination h2 + u * hr
  have hprime_two : ∀ (j1 j2 j3 : Fin 3), j1 ≠ j3 → j2 ≠ j3 →
      (∀ i : Fin 3, i = j1 ∨ i = j2 ∨ i = j3) →
      (Ideal.span {MvPolynomial.X j1, MvPolynomial.X j2} : Ideal (MvPolynomial (Fin 3) ℂ)).IsPrime := by
    intro j1 j2 j3 h13 h23 hcov
    let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval (fun i : Fin 3 ↦ if i = j3 then Polynomial.X else 0)
    have hker : RingHom.ker φ.toRingHom = Ideal.span {MvPolynomial.X j1, MvPolynomial.X j2} := by
      ext f
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      constructor
      · intro h0
        let π : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
          MvPolynomial.aeval (fun i : Fin 3 ↦ if i = j3 then MvPolynomial.X j3 else 0)
        have hdecomp : ∀ p : MvPolynomial (Fin 3) ℂ, ∃ q1 q2 : MvPolynomial (Fin 3) ℂ,
            p - π p = q1 * MvPolynomial.X j1 + q2 * MvPolynomial.X j2 := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C c => exact ⟨0, 0, by simp [π]⟩
          | add p₁ p₂ h₁ h₂ =>
            rcases h₁ with ⟨a1, b1, hab1⟩; rcases h₂ with ⟨a2, b2, hab2⟩
            exact ⟨a1 + a2, b1 + b2, by rw [map_add]; linear_combination hab1 + hab2⟩
          | mul_X p i ih =>
            rcases ih with ⟨a, b, hab⟩
            rcases hcov i with rfl | rfl | rfl
            · refine ⟨p, 0, ?_⟩
              simp [π, h13]
            · refine ⟨0, p, ?_⟩
              simp [π, h23]
            · refine ⟨a * MvPolynomial.X i, b * MvPolynomial.X i, ?_⟩
              have hpi : π (p * MvPolynomial.X i) = π p * MvPolynomial.X i := by
                rw [map_mul]; simp [π]
              rw [hpi]
              linear_combination MvPolynomial.X i * hab
        rcases hdecomp f with ⟨q1, q2, hq⟩
        let ψ : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ := Polynomial.aeval (MvPolynomial.X j3)
        have hcomp : ψ (φ f) = π f := by
          have hhom : ψ.comp φ = π :=
            MvPolynomial.algHom_ext fun i ↦ by by_cases hi : i = j3 <;> simp [φ, ψ, π, hi]
          exact AlgHom.congr_fun hhom f
        rw [h0, map_zero] at hcomp
        rw [← hcomp, sub_zero] at hq
        exact Ideal.mem_span_pair.mpr ⟨q1, q2, hq.symm⟩
      · intro hf
        rw [Ideal.mem_span_pair] at hf
        rcases hf with ⟨a, b, rfl⟩
        simp [φ, h13, h23]
    rw [← hker]
    exact RingHom.ker_isPrime _
  have hrad1 : I₁.radical = Ideal.span {x, s} := by
    apply le_antisymm
    · have hprime : (Ideal.span {x, s}).IsPrime :=
        hprime_two 0 1 2 (by decide) (by decide) (fun i ↦ by fin_cases i <;> simp)
      exact hprime.radical_le_iff.mpr (Ideal.span_le.mpr (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact Ideal.subset_span (by simp)
        · rw [sq]; exact (Ideal.span {x, s}).mul_mem_left s (Ideal.subset_span (by simp))))
    · rw [Ideal.span_le]
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact Ideal.le_radical (Ideal.subset_span (by simp))
      · exact ⟨2, Ideal.subset_span (by simp)⟩
  have hrad2 : I₂.radical = Ideal.span {x, u} :=
    (hprime_two 0 2 1 (by decide) (by decide) (fun i ↦ by fin_cases i <;> simp)).radical
  have hradI : I.radical = Ideal.span {x, s * u} := by
    rw [hI_eq, Ideal.radical_inf, hrad1, hrad2]
    apply le_antisymm
    · intro f ⟨hf1, hf2⟩
      change f ∈ Ideal.span {x, s} at hf1
      change f ∈ Ideal.span {x, u} at hf2
      rw [Ideal.mem_span_pair] at hf1 hf2 ⊢
      rcases hf1 with ⟨a1, b1, h1⟩
      rcases hf2 with ⟨a2, b2, h2⟩
      have hev1 : evX f = evX b1 * MvPolynomial.X 0 := by rw [← h1]; simp [evX, x, s, OMA.S_mo_468848.x, OMA.S_mo_468848.s]
      have hev2 : evX f = evX b2 * MvPolynomial.X 1 := by rw [← h2]; simp [evX, x, u, OMA.S_mo_468848.x, OMA.S_mo_468848.u]
      have h0coeff : ∀ m : Fin 2 →₀ ℕ, m 0 = 0 → (evX b2).coeff m = 0 := by
        intro m hm
        have h1c := congrArg (MvPolynomial.coeff (m + Finsupp.single 1 1)) (hev2.symm.trans hev1)
        have hl : (evX b2 * MvPolynomial.X 1).coeff (m + Finsupp.single 1 1) = (evX b2).coeff m := by
          rw [MvPolynomial.coeff_mul_X']; simp
        have hr : (evX b1 * MvPolynomial.X 0).coeff (m + Finsupp.single 1 1) = 0 := by
          rw [mul_comm, MvPolynomial.coeff_X_mul']
          rw [if_neg]
          intro hpos
          simp [hm] at hpos
        rw [hl, hr] at h1c; exact h1c
      have hXdvd : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ∣ evX b2 := by
        refine ⟨∑ m ∈ (evX b2).support, MvPolynomial.monomial (m - Finsupp.single 0 1) ((evX b2).coeff m), ?_⟩
        rw [Finset.mul_sum]
        conv_lhs => rw [(evX b2).as_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hge : 1 ≤ m 0 := by
          by_contra hlt
          exact (MvPolynomial.mem_support_iff.mp hm) (h0coeff m (by omega))
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.monomial (Finsupp.single 0 1) 1 by rw [← pow_one (MvPolynomial.X 0), MvPolynomial.X_pow_eq_monomial]]
        rw [MvPolynomial.monomial_mul, one_mul]
        apply congrArg (fun k : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial k ((evX b2).coeff m))
        ext i
        fin_cases i
        · simp [Nat.add_sub_cancel' hge]
        · simp
      rcases hXdvd with ⟨q2, hq2⟩
      let emb : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
        MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then s else u)
      have hdiff_ker : evX (b2 - emb q2 * s) = 0 := by
        have hev_emb : evX (emb q2) = q2 := by
          have hhom : evX.comp emb = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) :=
            MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [evX, emb, s, u, OMA.S_mo_468848.s, OMA.S_mo_468848.u]
          exact AlgHom.congr_fun hhom q2
        rw [map_sub, map_mul, hev_emb, hq2]
        simp [evX, s, OMA.S_mo_468848.s, mul_comm]
      rcases Ideal.mem_span_singleton.mp ((hevX_ker _).mp hdiff_ker) with ⟨r, hr⟩
      exact ⟨a2 + r * u, emb q2, by linear_combination h2 - u * hr⟩
    · refine le_inf ?_ ?_
      · rw [Ideal.span_le]; intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact Ideal.subset_span (by simp)
        · exact (Ideal.span {x, s}).mul_mem_right u (Ideal.subset_span (by simp))
      · rw [Ideal.span_le]; intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact Ideal.subset_span (by simp)
        · exact (Ideal.span {x, u}).mul_mem_left s (Ideal.subset_span (by simp))
  have hrad_sup : (I₁ ⊔ I₂).radical = Ideal.span {x, s, u} := by
    apply le_antisymm
    · have hmax : (Ideal.span {x, s, u} : Ideal (MvPolynomial (Fin 3) ℂ)).IsPrime := by
        let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun _ ↦ 0)
        have hker : RingHom.ker φ.toRingHom = Ideal.span {x, s, u} := by
          ext f
          simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          constructor
          · intro h0
            have hdecomp : ∀ p : MvPolynomial (Fin 3) ℂ, ∃ a b c : MvPolynomial (Fin 3) ℂ,
                p - MvPolynomial.C (φ p) = a * x + b * s + c * u := by
              intro p
              induction p using MvPolynomial.induction_on with
              | C r => exact ⟨0, 0, 0, by simp [φ]⟩
              | add p₁ p₂ h₁ h₂ =>
                rcases h₁ with ⟨a1, b1, c1, e1⟩; rcases h₂ with ⟨a2, b2, c2, e2⟩
                exact ⟨a1 + a2, b1 + b2, c1 + c2, by rw [map_add, map_add]; linear_combination e1 + e2⟩
              | mul_X p i ih =>
                fin_cases i
                · exact ⟨p, 0, 0, by simp [φ, x, OMA.S_mo_468848.x]⟩
                · exact ⟨0, p, 0, by simp [φ, s, OMA.S_mo_468848.s]⟩
                · exact ⟨0, 0, p, by simp [φ, u, OMA.S_mo_468848.u]⟩
            rcases hdecomp f with ⟨a, b, c, habc⟩
            rw [h0, map_zero, sub_zero] at habc
            have : f = a * x + b * s + c * u := habc
            rw [this]
            refine (Ideal.span {x, s, u}).add_mem ((Ideal.span {x, s, u}).add_mem ?_ ?_) ?_
            · exact (Ideal.span {x, s, u}).mul_mem_left a (Ideal.subset_span (by simp))
            · exact (Ideal.span {x, s, u}).mul_mem_left b (Ideal.subset_span (by simp))
            · exact (Ideal.span {x, s, u}).mul_mem_left c (Ideal.subset_span (by simp))
          · intro hf
            have hle : Ideal.span {x, s, u} ≤ RingHom.ker φ.toRingHom := by
              rw [Ideal.span_le]; intro z hz
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl <;> simp [φ, x, s, u, OMA.S_mo_468848.x, OMA.S_mo_468848.s, OMA.S_mo_468848.u]
            exact hle hf
        rw [← hker]; exact RingHom.ker_isPrime _
      exact hmax.radical_le_iff.mpr (sup_le
        (Ideal.span_le.mpr (by
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact Ideal.subset_span (by simp)
          · rw [sq]; exact (Ideal.span {x, s, u}).mul_mem_left s (Ideal.subset_span (by simp))))
        (Ideal.span_le.mpr (by
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact Ideal.subset_span (by simp)
          · exact Ideal.subset_span (by simp))))
    · rw [Ideal.span_le]; intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Ideal.le_radical (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
      · exact ⟨2, Ideal.mem_sup_left (Ideal.subset_span (by simp))⟩
      · exact Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  have hs_not_mem : s ∉ I₁ := by
    intro hs
    rw [hmem_I1] at hs
    rcases hs with ⟨a, b, hab⟩
    have h2 := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) hab
    have hl : s.coeff (Finsupp.single 1 1) = 1 := by
      simp [s, OMA.S_mo_468848.s, MvPolynomial.coeff_X]
    have hr1 : (a * x).coeff (Finsupp.single 1 1) = 0 := by
      rw [mul_comm, MvPolynomial.coeff_X_mul']
      simp
    have hr2 : (b * s ^ 2).coeff (Finsupp.single 1 1) = 0 := by
      rw [mul_comm, show s ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) 1 by
        simp [s, OMA.S_mo_468848.s, MvPolynomial.X_pow_eq_monomial]]
      rw [MvPolynomial.coeff_monomial_mul']
      rw [if_neg]
      intro hle
      have := hle 1
      simp at this
    rw [hl, MvPolynomial.coeff_add, hr1, hr2, add_zero] at h2
    exact one_ne_zero h2
  refine ⟨hI_eq, hrad1, hrad2, hradI, hrad_sup, hs_not_mem, ?_⟩
  rw [hrad1]
  exact Ideal.subset_span (by simp)
