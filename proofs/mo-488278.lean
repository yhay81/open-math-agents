import OMAStatements.S_mo_488278

-- Problem: Conjugation action of G on Hom(π, G) and its stabilizer (MathOverflow 488278)
-- Upstream: statements/mo-488278.lean (declaration OMA.S_mo_488278.main)
-- Credit: @yhay81

open OMA.S_mo_488278 in
theorem OMA.solution : type_of% @OMA.S_mo_488278.main := by
  intro π G _ _ g g₁ g₂ ρ
  have hstab : conjAct g ρ = ρ ↔ g ∈ Subgroup.centralizer (ρ.range : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro h y hy
      rcases hy with ⟨x, rfl⟩
      have hx : g * ρ x * g⁻¹ = ρ x := congrArg (fun f : π →* G => f x) h
      calc ρ x * g = (g * ρ x * g⁻¹) * g := by rw [hx]
        _ = g * ρ x := by rw [mul_assoc, inv_mul_cancel, mul_one]
    · intro h
      ext x
      change g * ρ x * g⁻¹ = ρ x
      have hx : ρ x * g = g * ρ x := h (ρ x) ⟨x, rfl⟩
      rw [← hx, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨?_, ?_, hstab, ?_, ?_⟩
  · ext x; simp [conjAct]
  · ext x; simp [conjAct, mul_assoc]
  · intro hg
    rw [hstab, Subgroup.mem_centralizer_iff]
    intro y _
    exact (Subgroup.mem_center_iff.1 hg) y
  · ext x
    simp only [MonoidHom.mem_ker, conjAct, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro hx
      have h1 : g⁻¹ * (g * ρ x * g⁻¹) * g = g⁻¹ * 1 * g := by rw [hx]
      simpa [mul_assoc] using h1
    · intro hx
      simp [hx]
