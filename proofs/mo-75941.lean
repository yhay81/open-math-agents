import OMAStatements.S_mo_75941

open OMA.S_mo_75941

theorem OMA.solution : type_of% @OMA.S_mo_75941.main := by
  intro G α _ N hN ϑ hclass
  let I : Subgroup G :=
    { carrier := {g : G | ∀ h : N, ϑ ⟨g * h.1 * g⁻¹, hN.conj_mem h.1 h.2 g⟩ = ϑ h}
      one_mem' := fun h => by
        have heq : (⟨1 * h.1 * 1⁻¹, hN.conj_mem h.1 h.2 1⟩ : N) = h := by
          ext; simp
        rw [heq]
      mul_mem' := fun {a b} ha hb h => by
        let hb' : N := ⟨b * h.1 * b⁻¹, hN.conj_mem h.1 h.2 b⟩
        have heq : (⟨a * b * h.1 * (a * b)⁻¹, hN.conj_mem h.1 h.2 (a * b)⟩ : N) =
            ⟨a * hb'.1 * a⁻¹, hN.conj_mem hb'.1 hb'.2 a⟩ := by
          ext
          simp [hb', mul_assoc]
        rw [heq, ha hb', hb h]
      inv_mem' := fun {a} ha h => by
        let ha' : N := ⟨a⁻¹ * h.1 * a⁻¹⁻¹, hN.conj_mem h.1 h.2 a⁻¹⟩
        have heq : (⟨a * ha'.1 * a⁻¹, hN.conj_mem ha'.1 ha'.2 a⟩ : N) = h := by
          ext
          simp [ha', mul_assoc]
        have h1 := ha ha'
        rw [heq] at h1
        exact h1.symm }
  refine ⟨I, fun g => Iff.rfl, fun n hn h => ?_⟩
  have heq : (⟨n * h.1 * n⁻¹, hN.conj_mem h.1 h.2 n⟩ : N) =
      (⟨n, hn⟩ : N) * h * (⟨n, hn⟩ : N)⁻¹ := by
    ext; rfl
  rw [heq]
  exact hclass h ⟨n, hn⟩
