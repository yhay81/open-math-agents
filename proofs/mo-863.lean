import OMAStatements.S_mo_863
import Mathlib

namespace OMA.P_mo_863

open OMA.S_mo_863

end OMA.P_mo_863

open OMA.P_mo_863 OMA.S_mo_863 in
theorem OMA.solution : type_of% @OMA.S_mo_863.main := by
  intro R _ _ M _ α A _ φ p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact {
      isUnit_of_map := fun u _ => ⟨⟨u, u⁻¹, mul_inv_cancel u, inv_mul_cancel u⟩, rfl⟩
      inj_on_units := fun u₁ u₂ _ h => Units.ext h
      surj_units := fun u => ⟨u, rfl⟩ }
  · exact {
      isUnit_of_map := fun _ h => h
      inj_on_units := fun _ _ _ h => h
      surj_units := fun u => ⟨u.val, rfl⟩ }
  · intro hlog
    let toF : Mˣ → Rˣ := fun u => Units.map α u
    have hbij : Function.Bijective toF := by
      refine ⟨fun u₁ u₂ h => ?_, fun v => ?_⟩
      · apply Units.ext
        exact hlog.inj_on_units u₁.val u₂.val (u₁.map α).isUnit (congr_arg Units.val h)
      · obtain ⟨m, hm⟩ := hlog.surj_units v
        have hmu : IsUnit m := hlog.isUnit_of_map m (by rw [hm]; exact v.isUnit)
        obtain ⟨u, hu⟩ := hmu
        exact ⟨u, Units.ext (by change α u.val = v.val; rw [hu, hm])⟩
    exact ⟨MulEquiv.ofBijective (Units.map α) hbij⟩
  · have hdeg_unit : ∀ q : Polynomial R, IsUnit q → q.natDegree = 0 := fun q hq => by
      obtain ⟨u, rfl⟩ := hq
      exact Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hzero_of_unit : ∀ q : Multiplicative ℕ × (Polynomial R)ˣ,
        IsUnit (divLog q) → Multiplicative.toAdd q.1 = 0 := fun q hq => by
      have hd := hdeg_unit _ hq
      have hne : q.2.val ≠ 0 := q.2.isUnit.ne_zero
      change (Polynomial.X ^ Multiplicative.toAdd q.1 * q.2.val).natDegree = 0 at hd
      rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hne,
        Polynomial.natDegree_X_pow] at hd
      omega
    exact {
      isUnit_of_map := fun q hq => by
        have h0 := hzero_of_unit q hq
        have h1 : q.1 = 1 := Multiplicative.toAdd.injective (by simpa using h0)
        rw [show q = (1, q.2) from Prod.ext h1 rfl]
        exact ⟨⟨(1, q.2), (1, q.2⁻¹), by simp, by simp⟩, rfl⟩
      inj_on_units := fun q₁ q₂ h1 h2 => by
        have hz1 := hzero_of_unit q₁ h1
        have hz2 := hzero_of_unit q₂ (by rwa [← h2])
        have hfst : q₁.1 = q₂.1 := Multiplicative.toAdd.injective (by rw [hz1, hz2])
        have hval : q₁.2.val = q₂.2.val := by
          change Polynomial.X ^ Multiplicative.toAdd q₁.1 * q₁.2.val =
            Polynomial.X ^ Multiplicative.toAdd q₂.1 * q₂.2.val at h2
          rw [hz1, hz2, pow_zero, one_mul, one_mul] at h2
          exact h2
        exact Prod.ext hfst (Units.ext hval)
      surj_units := fun u => ⟨(1, u), by simp [divLog]⟩ }
  · constructor
    · intro hp
      have h1 : IsUnit p.1 := (Prod.isUnit_iff.mp hp).1
      obtain ⟨u, hu⟩ := h1
      have hinv : Multiplicative.toAdd u.val + Multiplicative.toAdd u.inv = 0 := by
        rw [← toAdd_mul, u.val_inv, toAdd_one]
      have : Multiplicative.toAdd p.1 = Multiplicative.toAdd u.val := by rw [hu]
      omega
    · intro h0
      have h1 : p.1 = 1 := Multiplicative.toAdd.injective (by simpa using h0)
      rw [show p = (1, p.2) from Prod.ext h1 rfl]
      exact ⟨⟨(1, p.2), (1, p.2⁻¹), by simp, by simp⟩, rfl⟩
  · let ψ0 : ℤ →+ A :=
      { toFun := fun z =>
          match z with
          | Int.ofNat n => φ n
          | Int.negSucc n => -φ (n + 1)
        map_zero' := map_zero φ
        map_add' := fun a b => by
          cases a with
          | ofNat m =>
            cases b with
            | ofNat n =>
              change φ (m + n) = φ m + φ n
              exact map_add φ m n
            | negSucc n =>
              by_cases h : n + 1 ≤ m
              · have heq : (Int.ofNat m) + (Int.negSucc n) = Int.ofNat (m - (n + 1)) := by
                  simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
                rw [heq]
                change φ (m - (n + 1)) = φ m + -φ (n + 1)
                have := map_add φ (m - (n + 1)) (n + 1)
                rw [Nat.sub_add_cancel h] at this
                rw [this]; abel
              · have heq : (Int.ofNat m) + (Int.negSucc n) = Int.negSucc (n - m) := by
                  simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
                rw [heq]
                change -φ (n - m + 1) = φ m + -φ (n + 1)
                have := map_add φ m (n - m + 1)
                rw [show m + (n - m + 1) = n + 1 by omega] at this
                rw [this]; abel
          | negSucc m =>
            cases b with
            | ofNat n =>
              by_cases h : m + 1 ≤ n
              · have heq : (Int.negSucc m) + (Int.ofNat n) = Int.ofNat (n - (m + 1)) := by
                  simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
                rw [heq]
                change φ (n - (m + 1)) = -φ (m + 1) + φ n
                have := map_add φ (m + 1) (n - (m + 1))
                rw [Nat.add_sub_cancel' h] at this
                rw [this]; abel
              · have heq : (Int.negSucc m) + (Int.ofNat n) = Int.negSucc (m - n) := by
                  simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
                rw [heq]
                change -φ (m - n + 1) = -φ (m + 1) + φ n
                have := map_add φ (m - n + 1) n
                rw [show m - n + 1 + n = m + 1 by omega] at this
                rw [this]; abel
            | negSucc n =>
              have heq : (Int.negSucc m) + (Int.negSucc n) = Int.negSucc (m + n + 1) := by omega
              rw [heq]
              change -φ (m + n + 2) = -φ (m + 1) + -φ (n + 1)
              rw [show m + n + 2 = (m + 1) + (n + 1) by omega, map_add]; abel }
    refine ⟨ψ0, fun _ => rfl, fun ψ hψ => AddMonoidHom.ext fun z => ?_⟩
    cases z with
    | ofNat n => exact hψ n
    | negSucc n =>
      have hpos := hψ (n + 1)
      have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      rw [hneg, map_neg, hpos]
      rfl
