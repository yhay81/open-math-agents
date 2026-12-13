import OMAStatements.S_mo_380417

theorem OMA.solution : type_of% @OMA.S_mo_380417.main := by
  intro G _ H hab
  dsimp only
  set C := Subgroup.centralizer (H : Set G)
  set N := Subgroup.normalizer (H : Set G)
  have hHC : H ≤ C := fun a ha =>
    Subgroup.mem_centralizer_iff.mpr fun b hb => hab b hb a ha
  have hCN : C ≤ N := fun c hc h => by
    have hcomm := Subgroup.mem_centralizer_iff.mp hc
    constructor
    · intro hh
      have heq : c * h * c⁻¹ = h := by rw [← hcomm h hh, mul_inv_cancel_right]
      rwa [heq]
    · intro hch
      have heq : (c * h * c⁻¹) * c = c * (c * h * c⁻¹) := hcomm _ hch
      rw [inv_mul_cancel_right] at heq
      have h2 : h = c * h * c⁻¹ := mul_left_cancel heq
      rwa [h2]
  have hnormC : (H.subgroupOf C).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hHC).mpr hCN
  have hnormN : (H.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (hHC.trans hCN)).mpr le_rfl
  refine ⟨hHC, hCN, hnormC, hnormN, hnormC, hnormN, ?_⟩
  let incl : C →* N := Subgroup.inclusion hCN
  have hmap : H.subgroupOf C ≤ (H.subgroupOf N).comap incl := fun c hc => hc
  let φ : (C ⧸ H.subgroupOf C) →* (N ⧸ H.subgroupOf N) :=
    QuotientGroup.map (H.subgroupOf C) (H.subgroupOf N) incl hmap
  refine ⟨φ, ?_⟩
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H c =>
    have h1 : QuotientGroup.mk (s := H.subgroupOf N) (incl c) = 1 := hq
    rw [QuotientGroup.eq_one_iff] at h1
    exact (QuotientGroup.eq_one_iff c).mpr h1
