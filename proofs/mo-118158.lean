import OMAStatements.S_mo_118158
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_118158.main := by
  intro R _ S p hmax hdisj
  dsimp only
  set ι : R →+* Localization S := algebraMap R (Localization S)
  set pS : Ideal (Localization S) := p.map ι
  have hunit : ∀ s ∈ S, IsUnit (Ideal.Quotient.mk p s) := by
    intro s hs
    letI : Field (R ⧸ p) := Ideal.Quotient.field p
    have hne : Ideal.Quotient.mk p s ≠ 0 := by
      intro h0
      have hmem : s ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp h0
      exact Set.disjoint_left.mp hdisj hs hmem
    exact IsUnit.mk0 _ hne
  have hcomap : pS.comap ι = p := by
    apply le_antisymm
    · intro r hr
      change ι r ∈ pS at hr
      rw [IsLocalization.mem_map_algebraMap_iff S (Localization S)] at hr
      rcases hr with ⟨⟨a, s⟩, ha⟩
      have hmk : Localization.mk (a : R) s = Localization.mk r 1 := by
        calc Localization.mk (a : R) s = IsLocalization.mk' (Localization S) (a : R) s := by rw [Localization.mk_eq_mk']
          _ = ι r := IsLocalization.mk'_eq_iff_eq_mul.mpr ha.symm
          _ = Localization.mk r 1 := (Localization.mk_one_eq_algebraMap r).symm
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hmk
      rcases hmk with ⟨c, hc⟩
      have hcs : ((c * s : S) : R) * r ∈ p := by
        have heq : ((c * s : S) : R) * r = (c : R) * (a : R) := by
          dsimp only at hc
          change (c : R) * (s : R) * r = (c : R) * (a : R)
          simp only [OneMemClass.coe_one, one_mul] at hc
          exact by linear_combination -hc
        rw [heq]
        exact p.mul_mem_left c.1 a.2
      exact (hmax.isPrime.mem_or_mem hcs).resolve_left (Set.disjoint_left.mp hdisj (c * s).2)
    · exact Ideal.le_comap_map
  have hne_top : pS ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ pS.comap ι := by
      change ι 1 ∈ pS
      rw [htop]; exact Submodule.mem_top
    rw [hcomap] at h1
    exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one)
  let qmap : R →+* (Localization S ⧸ pS) := (Ideal.Quotient.mk pS).comp ι
  let liftF : (R ⧸ p) →+* (Localization S ⧸ pS) :=
    Ideal.Quotient.lift p qmap (fun r hr ↦ by
      change Ideal.Quotient.mk pS (ι r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ι hr))
  have hinj : Function.Injective liftF := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Quotient.inductionOn' with
    | h r =>
      change Ideal.Quotient.mk pS (ι r) = 0 at hx
      have hmem : ι r ∈ pS := Ideal.Quotient.eq_zero_iff_mem.mp hx
      rw [← Ideal.mem_comap, hcomap] at hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hsurj : Function.Surjective liftF := by
    intro y
    induction y using Quotient.inductionOn' with
    | h z =>
      induction z using Localization.induction_on with
      | H p_pair =>
        rcases p_pair with ⟨a, s⟩
        obtain ⟨u, hu⟩ := hunit s.1 s.2
        refine ⟨Ideal.Quotient.mk p a * (u⁻¹ : (R ⧸ p)ˣ).1, ?_⟩
        change liftF (Ideal.Quotient.mk p a * (u⁻¹ : (R ⧸ p)ˣ).1) = Ideal.Quotient.mk pS (Localization.mk a s)
        rw [map_mul]
        have hs_eq : liftF (Ideal.Quotient.mk p s.1) = Ideal.Quotient.mk pS (ι s.1) := rfl
        have ha_eq : liftF (Ideal.Quotient.mk p a) = Ideal.Quotient.mk pS (ι a) := rfl
        have hmul : Ideal.Quotient.mk pS (ι s.1) * Ideal.Quotient.mk pS (Localization.mk a s) =
            Ideal.Quotient.mk pS (ι a) := by
          rw [← map_mul]
          congr 1
          change algebraMap R (Localization S) s.1 * Localization.mk a s = algebraMap R (Localization S) a
          rw [Localization.mk_eq_mk', IsLocalization.mk'_spec']
        have hlu : liftF u.1 * liftF (u⁻¹ : (R ⧸ p)ˣ).1 = 1 := by
          rw [← map_mul, u.mul_inv, map_one]
        rw [hu] at hlu
        calc liftF (Ideal.Quotient.mk p a) * liftF (u⁻¹ : (R ⧸ p)ˣ).1
            = (Ideal.Quotient.mk pS (ι s.1) * Ideal.Quotient.mk pS (Localization.mk a s)) * liftF (u⁻¹ : (R ⧸ p)ˣ).1 := by
                rw [ha_eq, ← hmul]
          _ = Ideal.Quotient.mk pS (Localization.mk a s) * (liftF (Ideal.Quotient.mk p s.1) * liftF (u⁻¹ : (R ⧸ p)ˣ).1) := by
                rw [hs_eq]; ring
          _ = Ideal.Quotient.mk pS (Localization.mk a s) * 1 := by rw [hlu]
          _ = Ideal.Quotient.mk pS (Localization.mk a s) := mul_one _
  exact ⟨hunit, hcomap, hne_top, ⟨RingEquiv.ofBijective liftF ⟨hinj, hsurj⟩, fun _ ↦ rfl⟩⟩
