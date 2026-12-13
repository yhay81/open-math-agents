import OMAStatements.S_mo_454274
import Mathlib.GroupTheory.OrderOfElement

theorem OMA.solution : type_of% @OMA.S_mo_454274.main := by
  intro H _ S D hfin hnt hSD hdiv
  have : Finite S := hfin
  have : Nontrivial S := hnt
  have hcard_pos : 0 < Nat.card S := Nat.card_pos
  obtain ⟨s, hs0⟩ := exists_ne (0 : S)
  obtain ⟨d, _, hd⟩ := hdiv s.val (hSD s.2) (Nat.card S) hcard_pos.ne'
  have hkill : ∀ x : S, Nat.card S • x = 0 := fun x => by
    have hdvd : addOrderOf x ∣ Nat.card S := addOrderOf_dvd_natCard x
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd
  constructor
  · rintro ⟨r, hr⟩
    have h1 : s = r (Nat.card S • d) := by rw [hd, hr]
    rw [map_nsmul, hkill (r d)] at h1
    exact hs0 h1
  · rintro ⟨K, hinf, hsup⟩
    have hd_mem : d ∈ S ⊔ K := hsup.symm ▸ trivial
    rw [AddSubgroup.mem_sup] at hd_mem
    obtain ⟨a, haS, b, hbK, hab⟩ := hd_mem
    have hna : Nat.card S • a = 0 := congrArg Subtype.val (hkill ⟨a, haS⟩)
    have hsK : s.val ∈ K := by
      have hnb : Nat.card S • b ∈ K := K.nsmul_mem hbK (Nat.card S)
      have heq : s.val = Nat.card S • b := by
        rw [← hd, ← hab, nsmul_add, hna, zero_add]
      rwa [heq]
    have hs_bot : s.val ∈ (⊥ : AddSubgroup H) := by
      rw [← hinf]
      exact ⟨s.2, hsK⟩
    rw [AddSubgroup.mem_bot] at hs_bot
    exact hs0 (Subtype.ext hs_bot)
