import OMAStatements.S_mo_396320
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.OrderOfElement

theorem OMA.solution : type_of% @OMA.S_mo_396320.main := by
  intro F _ _
  haveI : IsCyclic Fˣ := inferInstance
  refine ⟨inferInstance, fun n => ?_⟩
  let m := Fintype.card F - 1
  have hm_card : Nat.card Fˣ = m := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
  have hm_pos : 0 < m := by
    rw [← hm_card]
    exact Nat.card_pos
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [hm_card] at hg
  let d := Nat.gcd n m
  let k := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hm_pos
  have hdm : d ∣ m := Nat.gcd_dvd_right n m
  have hdn : d ∣ n := Nat.gcd_dvd_left n m
  have hdk : k * d = m := Nat.div_mul_cancel hdm
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hm_pos hdm) hd_pos
  let f : Fin d → {x : Fˣ // x ^ n = 1} := fun i =>
    ⟨g ^ (k * i.val), by
      rw [← pow_mul]
      have hdiv : orderOf g ∣ k * i.val * n := by
        rw [hg]
        obtain ⟨q, hq⟩ := hdn
        refine ⟨i.val * q, ?_⟩
        calc k * i.val * n = k * i.val * (d * q) := by rw [hq]
          _ = (k * d) * (i.val * q) := by ring
          _ = m * (i.val * q) := by rw [hdk]
      exact orderOf_dvd_iff_pow_eq_one.mp hdiv⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hpow : g ^ (k * i.val) = g ^ (k * j.val) := congrArg Subtype.val hij
    have hlt_i : k * i.val < orderOf g := by
      rw [hg, ← hdk]
      exact Nat.mul_lt_mul_of_pos_left i.isLt hk_pos
    have hlt_j : k * j.val < orderOf g := by
      rw [hg, ← hdk]
      exact Nat.mul_lt_mul_of_pos_left j.isLt hk_pos
    have hmul : k * i.val = k * j.val := by
      rcases le_total (k * i.val) (k * j.val) with hle | hle
      · have hsub : g ^ (k * j.val - k * i.val) = 1 := by
          rw [pow_sub _ hle, hpow, mul_inv_cancel]
        have hdvd := orderOf_dvd_of_pow_eq_one hsub
        have hzero : k * j.val - k * i.val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · have hsub : g ^ (k * i.val - k * j.val) = 1 := by
          rw [pow_sub _ hle, hpow, mul_inv_cancel]
        have hdvd := orderOf_dvd_of_pow_eq_one hsub
        have hzero : k * i.val - k * j.val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hk_pos hmul)
  have hf_surj : Function.Surjective f := by
    intro ⟨x, hx⟩
    have hgen : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hg, hm_card]
    have hx_mem : x ∈ Subgroup.zpowers g := hgen.symm ▸ Subgroup.mem_top x
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
    have hpos_m : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
    let r : ℕ := (z % (m : ℤ)).toNat
    have hr_lt : r < m := by
      have h1 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (ne_of_gt hpos_m)
      have h2 : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z hpos_m
      omega
    have hgr : g ^ r = x := by
      have h1 : (r : ℤ) = z % (m : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt hpos_m))
      rw [← hz, ← zpow_natCast, h1, ← hg, zpow_mod_orderOf]
    have hgn : g ^ (r * n) = 1 := by
      rw [pow_mul, hgr, hx]
    have hmdvd : m ∣ r * n := by
      rw [← hg]
      exact orderOf_dvd_of_pow_eq_one hgn
    have hkdvd : k ∣ r := by
      have hcop : Nat.Coprime (n / d) k := Nat.coprime_div_gcd_div_gcd hd_pos
      have h1 : d * k ∣ d * (r * (n / d)) := by
        have hmul_eq : d * (r * (n / d)) = r * n := by
          calc d * (r * (n / d)) = r * (d * (n / d)) := by ring
            _ = r * n := by rw [Nat.mul_div_cancel' hdn]
        rw [hmul_eq, mul_comm d k, hdk]
        exact hmdvd
      have h2 : k ∣ r * (n / d) := (Nat.mul_dvd_mul_iff_left hd_pos).mp h1
      exact hcop.symm.dvd_of_dvd_mul_right h2
    obtain ⟨i, hi⟩ := hkdvd
    have hi_lt : i < d := by
      have : k * i < k * d := by rw [← hi, hdk]; exact hr_lt
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨⟨i, hi_lt⟩, Subtype.ext ?_⟩
    show g ^ (k * i) = x
    rw [← hi, hgr]
  have e : Fin d ≃ {x : Fˣ // x ^ n = 1} := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  rw [← Nat.card_congr e, Nat.card_fin]
