import OMAStatements.S_mo_353999
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

theorem OMA.solution : type_of% @OMA.S_mo_353999.main := by
  intro A B C _ _ _ φ ψ
  let K : AddSubgroup ψ.ker := ((ψ.comp φ).ker.map φ).addSubgroupOf ψ.ker
  let f₁ : (ψ.ker ⧸ K) →+ (B ⧸ φ.range) :=
    QuotientAddGroup.lift K ((QuotientAddGroup.mk' φ.range).comp ψ.ker.subtype) (by
      intro b hb
      rcases hb with ⟨a, _, ha⟩
      change QuotientAddGroup.mk b.1 = (0 : B ⧸ φ.range)
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨a, ha⟩)
  let f₂ : (B ⧸ φ.range) →+ (C ⧸ (ψ.comp φ).range) :=
    QuotientAddGroup.lift φ.range ((QuotientAddGroup.mk' (ψ.comp φ).range).comp ψ) (by
      intro b hb
      rcases hb with ⟨a, rfl⟩
      change QuotientAddGroup.mk (ψ (φ a)) = (0 : C ⧸ (ψ.comp φ).range)
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨a, rfl⟩)
  let f₃ : (C ⧸ (ψ.comp φ).range) →+ (C ⧸ ψ.range) :=
    QuotientAddGroup.lift (ψ.comp φ).range (QuotientAddGroup.mk' ψ.range) (by
      intro c hc
      rcases hc with ⟨a, rfl⟩
      change QuotientAddGroup.mk (ψ (φ a)) = (0 : C ⧸ ψ.range)
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨φ a, rfl⟩)
  have hf₁ : ∀ b : ψ.ker, f₁ (QuotientAddGroup.mk b) = QuotientAddGroup.mk b.1 := fun _ => rfl
  have hf₂ : ∀ b : B, f₂ (QuotientAddGroup.mk b) = QuotientAddGroup.mk (ψ b) := fun _ => rfl
  have hf₃ : ∀ c : C, f₃ (QuotientAddGroup.mk c) = QuotientAddGroup.mk c := fun _ => rfl
  refine ⟨f₁, f₂, f₃, hf₁, hf₂, hf₃, ?_, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    refine QuotientAddGroup.induction_on q (fun b hq => ?_) hq
    rw [hf₁, QuotientAddGroup.eq_zero_iff] at hq
    rcases hq with ⟨a, ha⟩
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨a, ?_, ha⟩
    change ψ (φ a) = 0
    rw [ha]
    exact b.2
  · ext q
    refine QuotientAddGroup.induction_on q fun b => ?_
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, hf₂, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨q', hq'⟩
      refine QuotientAddGroup.induction_on q' (fun b' hb' => ?_) hq'
      rw [hf₁, QuotientAddGroup.eq] at hb'
      rcases hb' with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      change ψ (φ a) = ψ b
      have hsub : b = b'.1 + φ a := by
        have h1 : -b'.1 + b = φ a := ha.symm
        calc b = b'.1 + (-b'.1 + b) := by abel
          _ = b'.1 + φ a := by rw [h1]
      rw [hsub, map_add, b'.2, zero_add]
    · rintro ⟨a, ha⟩
      have hker : b - φ a ∈ ψ.ker := by
        change ψ (b - φ a) = 0
        rw [map_sub, sub_eq_zero]
        exact ha.symm
      refine ⟨QuotientAddGroup.mk ⟨b - φ a, hker⟩, ?_⟩
      rw [hf₁, QuotientAddGroup.eq]
      refine ⟨a, ?_⟩
      change φ a = -(b - φ a) + b
      abel
  · ext q
    refine QuotientAddGroup.induction_on q fun c => ?_
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, hf₃, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨q', hq'⟩
      refine QuotientAddGroup.induction_on q' (fun b hb => ?_) hq'
      rw [hf₂, QuotientAddGroup.eq] at hb
      rcases hb with ⟨a, ha⟩
      refine ⟨b + φ a, ?_⟩
      rw [map_add]
      have h1 : -ψ b + c = ψ (φ a) := ha.symm
      calc ψ b + ψ (φ a) = ψ b + (-ψ b + c) := by rw [h1]
        _ = c := by abel
    · rintro ⟨b, hb⟩
      refine ⟨QuotientAddGroup.mk b, ?_⟩
      rw [hf₂, hb]
  · intro q
    refine QuotientAddGroup.induction_on q fun c => ?_
    exact ⟨QuotientAddGroup.mk c, rfl⟩
