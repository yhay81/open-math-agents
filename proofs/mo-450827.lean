import OMAStatements.S_mo_450827

/-!
Proof for MathOverflow 450827: an augmented commutative `k`-algebra `p : A →ₐ[k] k` whose
kernel `I` consists of nilpotent elements is a local ring with unique maximal ideal `I`.
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_450827.main := by
  intro k A _ _ _ I p hker hnil
  have hnt : Nontrivial A := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have h := congrArg p h01
    rw [map_zero, map_one] at h
    exact zero_ne_one h
  have hunit_iff : ∀ a : A, IsUnit a ↔ a ∉ I := by
    intro a
    constructor
    · intro hu haI
      have hpa : p a = 0 := by
        rw [← hker, RingHom.mem_ker] at haI
        exact haI
      have hpu : IsUnit (p a) := hu.map p.toRingHom
      rw [hpa] at hpu
      exact not_isUnit_zero hpu
    · intro haI
      have hpa : p a ≠ 0 := by
        intro h0
        apply haI
        rw [← hker, RingHom.mem_ker]
        exact h0
      have hyI : a - algebraMap k A (p a) ∈ I := by
        rw [← hker, RingHom.mem_ker]
        change p (a - algebraMap k A (p a)) = 0
        rw [map_sub, AlgHom.commutes]
        simp
      have hynil : IsNilpotent (a - algebraMap k A (p a)) := hnil _ hyI
      have hu : IsUnit (algebraMap k A (p a)) := (Ne.isUnit hpa).map (algebraMap k A)
      have ha_eq : a = algebraMap k A (p a) + (a - algebraMap k A (p a)) := by ring
      rw [ha_eq]
      exact hynil.isUnit_add_left_of_commute hu (Commute.all _ _)
  have hloc : IsLocalRing A := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    by_cases ha : a ∈ I
    · right
      rw [hunit_iff]
      intro h1a
      have hpa : p a = 0 := by
        rw [← hker, RingHom.mem_ker] at ha
        exact ha
      have hp1a : p (1 - a) = 0 := by
        rw [← hker, RingHom.mem_ker] at h1a
        exact h1a
      rw [map_sub, map_one, hpa, sub_zero] at hp1a
      exact one_ne_zero hp1a
    · left
      exact (hunit_iff a).mpr ha
  refine ⟨hloc, ?_⟩
  ext a
  rw [@IsLocalRing.mem_maximalIdeal A _ hloc, mem_nonunits_iff, hunit_iff, not_not]
