import OMAStatements.S_mo_420848

open MvPolynomial

namespace OMA_Helpers

open OMA.S_mo_420848

lemma pderiv_comm {σ R : Type} [CommRing R] (i j : σ) (f : MvPolynomial σ R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq]
  | mul_X p k ih =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, ih]
    have h1 : pderiv i (pderiv j (X k : MvPolynomial σ R)) = 0 := by
      rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp
    have h2 : pderiv j (pderiv i (X k : MvPolynomial σ R)) = 0 := by
      rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp
    rw [h1, h2]
    ring

lemma pderiv_permAct {k : Type} [CommRing k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (p : Fin n × Bool) (f : MvPolynomial (Fin n × Bool) k) :
    pderiv (σ p.1, p.2) (permAct σ f) = permAct σ (pderiv p f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [permAct]
  | add a b iha ihb =>
    simp only [map_add, iha, ihb]
  | mul_X a q ih =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, pderiv_X, map_add]
    have hX : permAct σ (X q : MvPolynomial (Fin n × Bool) k) = X (σ q.1, q.2) := rename_X _ _
    rw [hX, ih]
    have hiff : ((σ q.1, q.2) = (σ p.1, p.2)) ↔ (q = p) := by
      cases p; cases q
      simp [Prod.mk.injEq, σ.injective.eq_iff]
    by_cases hqp : q = p
    · subst hqp
      simp [pderiv_X]
    · have hneq : (σ q.1, q.2) ≠ (σ p.1, p.2) := fun h => hqp (hiff.mp h)
      simp [pderiv_X, hqp, hneq]

lemma eval_zero_permAct {k : Type} [CommRing k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n × Bool) k) :
    eval (0 : Fin n × Bool → k) (permAct σ f) = eval (0 : Fin n × Bool → k) f := by
  simp [permAct]

lemma eval_zero_pderiv_sym_eq {k : Type} [CommRing k] {n : ℕ}
    (f : MvPolynomial (Fin n × Bool) k) (hf : IsSymPoly f) (i j : Fin n) (b : Bool) :
    eval (0 : Fin n × Bool → k) (pderiv (i, b) f) =
    eval (0 : Fin n × Bool → k) (pderiv (j, b) f) := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  have h1 : permAct σ f = f := hf σ
  have h2 : pderiv (j, b) f = permAct σ (pderiv (i, b) f) := by
    have h := pderiv_permAct σ (i, b) f
    rw [h1] at h
    simpa [σ] using h
  rw [h2, eval_zero_permAct]

/-- The explicit `S_n`-invariant 1-form `ω₀ = ∑_{i < j} (y_j - y_i) d(x_j - x_i)`,
whose `dx_j`-coefficient is `∑_i (y_j - y_i)` and `dy_j`-coefficient is `0`. -/
noncomputable def omega0 (k : Type) [CommRing k] (n : ℕ) :
    Fin n × Bool → MvPolynomial (Fin n × Bool) k
  | (j, false) => ∑ i : Fin n, (X (j, true) - X (i, true))
  | (_, true) => 0

lemma isSymForm_omega0 (k : Type) [CommRing k] (n : ℕ) : IsSymForm (omega0 k n) := by
  intro σ p
  rcases p with ⟨j, b⟩
  cases b with
  | true =>
    simp [omega0]
  | false =>
    simp only [omega0, map_sum, map_sub, permAct, rename_X]
    exact Equiv.sum_comp σ fun i : Fin n =>
      (X (σ j, true) - X (i, true) : MvPolynomial (Fin n × Bool) k)

/-- Skew-symmetric functional `E(ω) = D_w(ω_{x_0} - ω_{x_1}) - D_v(ω_{y_0} - ω_{y_1})` at `0`,
where `D_v = ∂_{x_0} - ∂_{x_1}` and `D_w = ∂_{y_0} - ∂_{y_1}`. -/
noncomputable def evalCurv {k : Type} [CommRing k] {n : ℕ} (hn : 2 ≤ n)
    (ω : Fin n × Bool → MvPolynomial (Fin n × Bool) k) : k :=
  eval (0 : Fin n × Bool → k)
    (pderiv ((⟨0, by omega⟩ : Fin n), true)
        (ω ((⟨0, by omega⟩ : Fin n), false) - ω ((⟨1, by omega⟩ : Fin n), false)) -
     pderiv ((⟨1, by omega⟩ : Fin n), true)
        (ω ((⟨0, by omega⟩ : Fin n), false) - ω ((⟨1, by omega⟩ : Fin n), false)) -
     pderiv ((⟨0, by omega⟩ : Fin n), false)
        (ω ((⟨0, by omega⟩ : Fin n), true) - ω ((⟨1, by omega⟩ : Fin n), true)) +
     pderiv ((⟨1, by omega⟩ : Fin n), false)
        (ω ((⟨0, by omega⟩ : Fin n), true) - ω ((⟨1, by omega⟩ : Fin n), true)))

lemma evalCurv_exact_sym {k : Type} [CommRing k] {n : ℕ} (hn : 2 ≤ n)
    (g f : MvPolynomial (Fin n × Bool) k) (hg : IsSymPoly g) :
    evalCurv hn (fun p => g * pderiv p f) = 0 := by
  have hgy : eval (0 : Fin n × Bool → k) (pderiv ((⟨0, by omega⟩ : Fin n), true) g) =
      eval (0 : Fin n × Bool → k) (pderiv ((⟨1, by omega⟩ : Fin n), true) g) :=
    eval_zero_pderiv_sym_eq g hg ⟨0, by omega⟩ ⟨1, by omega⟩ true
  have hgx : eval (0 : Fin n × Bool → k) (pderiv ((⟨0, by omega⟩ : Fin n), false) g) =
      eval (0 : Fin n × Bool → k) (pderiv ((⟨1, by omega⟩ : Fin n), false) g) :=
    eval_zero_pderiv_sym_eq g hg ⟨0, by omega⟩ ⟨1, by omega⟩ false
  unfold evalCurv
  simp only [← mul_sub, Derivation.leibniz, smul_eq_mul, map_sub, map_add, map_mul]
  rw [pderiv_comm ((⟨0, by omega⟩ : Fin n), true) ((⟨0, by omega⟩ : Fin n), false),
      pderiv_comm ((⟨0, by omega⟩ : Fin n), true) ((⟨1, by omega⟩ : Fin n), false),
      pderiv_comm ((⟨1, by omega⟩ : Fin n), true) ((⟨0, by omega⟩ : Fin n), false),
      pderiv_comm ((⟨1, by omega⟩ : Fin n), true) ((⟨1, by omega⟩ : Fin n), false),
      hgy, hgx]
  ring

lemma evalCurv_omega0 {k : Type} [CommRing k] {n : ℕ} (hn : 2 ≤ n) :
    evalCurv hn (omega0 k n) = (2 * n : k) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hdiff : omega0 k n (i0, false) - omega0 k n (i1, false) =
      (n : MvPolynomial (Fin n × Bool) k) * (X (i0, true) - X (i1, true)) := by
    simp only [omega0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold evalCurv
  simp only [omega0, sub_self, map_zero, sub_zero, add_zero]
  change eval (0 : Fin n × Bool → k)
    (pderiv (i0, true) (∑ i : Fin n, (X (i0, true) - X (i, true)) -
      ∑ i : Fin n, (X (i1, true) - X (i, true))) -
     pderiv (i1, true) (∑ i : Fin n, (X (i0, true) - X (i, true)) -
      ∑ i : Fin n, (X (i1, true) - X (i, true)))) = (2 * n : k)
  change ∑ i : Fin n, (X (i0, true) - X (i, true)) -
      ∑ i : Fin n, (X (i1, true) - X (i, true)) = _ at hdiff
  rw [hdiff]
  have hp0 : pderiv (i0, true)
      ((n : MvPolynomial (Fin n × Bool) k) * (X (i0, true) - X (i1, true))) = n := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hC : (n : MvPolynomial (Fin n × Bool) k) = C (n : k) := (map_natCast C n).symm
    rw [hC, pderiv_C, mul_zero, add_zero, map_sub, pderiv_X_self,
      pderiv_X (i0, true) (i1, true)]
    have hne : (i1, true) ≠ (i0, true) := fun h => hi01 (congrArg Prod.fst h).symm
    simp [hne]
  have hp1 : pderiv (i1, true)
      ((n : MvPolynomial (Fin n × Bool) k) * (X (i0, true) - X (i1, true))) =
      -(n : MvPolynomial (Fin n × Bool) k) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hC : (n : MvPolynomial (Fin n × Bool) k) = C (n : k) := (map_natCast C n).symm
    rw [hC, pderiv_C, mul_zero, add_zero, map_sub, pderiv_X_self,
      pderiv_X (i1, true) (i0, true)]
    have hne : (i0, true) ≠ (i1, true) := fun h => hi01 (congrArg Prod.fst h)
    simp [hne]
  rw [hp0, hp1]
  simp only [map_sub, map_neg, map_natCast]
  ring

end OMA_Helpers

open OMA_Helpers OMA.S_mo_420848 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420848.main) := by
  rintro ⟨k, hk, hcz, n, hn, hall⟩
  obtain ⟨m, g, f, hsym, hrep⟩ := hall (omega0 k n) (isSymForm_omega0 k n)
  have hE1 : evalCurv hn (omega0 k n) = (2 * n : k) := evalCurv_omega0 hn
  have hE2 : evalCurv hn (omega0 k n) = 0 := by
    have hfun : omega0 k n = fun p => ∑ r : Fin m, g r * pderiv p (f r) := funext hrep
    rw [hfun]
    have hsum : ∑ r : Fin m, evalCurv hn (fun p => g r * pderiv p (f r)) = 0 :=
      Finset.sum_eq_zero fun r _ => evalCurv_exact_sym hn (g r) (f r) (hsym r).1
    rw [← hsum]
    unfold evalCurv
    simp only [← Finset.sum_sub_distrib, map_sub, map_add, map_sum,
      ← Finset.sum_add_distrib]
  have h2n : (2 * n : k) = 0 := hE1.symm.trans hE2
  have h2n_nat : ((2 * n : ℕ) : k) = 0 := by simpa [Nat.cast_mul] using h2n
  have h0 : 2 * n = 0 := Nat.cast_eq_zero.mp h2n_nat
  omega
