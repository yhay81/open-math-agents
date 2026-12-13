import OMAStatements.S_mo_250532

open Set

namespace OMA_Helpers

section OrbitMetric

variable {M Γ : Type} [MetricSpace M] [Group Γ] [MulAction Γ M]

private noncomputable def orbitDist (x y : M) : ℝ :=
  ⨅ g : Γ, dist x (g • y)

private lemma orbitDist_bddBelow (x y : M) : BddBelow (range fun g : Γ => dist x (g • y)) :=
  ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩

private lemma orbitDist_nonneg (x y : M) : 0 ≤ orbitDist (Γ := Γ) x y :=
  le_ciInf fun _ => dist_nonneg

private lemma orbitDist_le (x y : M) (g : Γ) : orbitDist (Γ := Γ) x y ≤ dist x (g • y) :=
  ciInf_le (orbitDist_bddBelow x y) g

private lemma orbitDist_self (x : M) : orbitDist (Γ := Γ) x x = 0 := by
  apply le_antisymm
  · calc orbitDist (Γ := Γ) x x ≤ dist x ((1 : Γ) • x) := orbitDist_le x x 1
      _ = 0 := by simp
  · exact orbitDist_nonneg x x

private lemma orbitDist_smul_left (hiso : ∀ (g : Γ) (x y : M), dist (g • x) (g • y) = dist x y)
    (a : Γ) (x y : M) : orbitDist (Γ := Γ) (a • x) y = orbitDist (Γ := Γ) x y := by
  apply le_antisymm
  · apply le_ciInf
    intro g
    calc orbitDist (Γ := Γ) (a • x) y ≤ dist (a • x) ((a * g) • y) := orbitDist_le (a • x) y (a * g)
      _ = dist (a • x) (a • (g • y)) := by rw [mul_smul]
      _ = dist x (g • y) := hiso a x (g • y)
  · apply le_ciInf
    intro g
    calc orbitDist (Γ := Γ) x y ≤ dist x ((a⁻¹ * g) • y) := orbitDist_le x y (a⁻¹ * g)
      _ = dist (a • x) (a • ((a⁻¹ * g) • y)) := (hiso a _ _).symm
      _ = dist (a • x) (g • y) := by rw [← mul_smul, mul_inv_cancel_left]

private lemma orbitDist_smul_right (b : Γ) (x y : M) :
    orbitDist (Γ := Γ) x (b • y) = orbitDist (Γ := Γ) x y := by
  apply le_antisymm
  · apply le_ciInf
    intro g
    calc orbitDist (Γ := Γ) x (b • y) ≤ dist x ((g * b⁻¹) • (b • y)) :=
          orbitDist_le x (b • y) (g * b⁻¹)
      _ = dist x (g • y) := by rw [← mul_smul, inv_mul_cancel_right]
  · apply le_ciInf
    intro g
    calc orbitDist (Γ := Γ) x y ≤ dist x ((g * b) • y) := orbitDist_le x y (g * b)
      _ = dist x (g • (b • y)) := by rw [mul_smul]

private lemma orbitDist_comm (hiso : ∀ (g : Γ) (x y : M), dist (g • x) (g • y) = dist x y)
    (x y : M) : orbitDist (Γ := Γ) x y = orbitDist (Γ := Γ) y x := by
  have hle : ∀ u v : M, orbitDist (Γ := Γ) u v ≤ orbitDist (Γ := Γ) v u := by
    intro u v
    apply le_ciInf
    intro g
    calc orbitDist (Γ := Γ) u v ≤ dist u (g⁻¹ • v) := orbitDist_le u v g⁻¹
      _ = dist (g • u) (g • (g⁻¹ • v)) := (hiso g _ _).symm
      _ = dist (g • u) v := by rw [← mul_smul, mul_inv_cancel, one_smul]
      _ = dist v (g • u) := dist_comm _ _
  exact le_antisymm (hle x y) (hle y x)

private lemma orbitDist_triangle (hiso : ∀ (g : Γ) (x y : M), dist (g • x) (g • y) = dist x y)
    (x y z : M) : orbitDist (Γ := Γ) x z ≤ orbitDist (Γ := Γ) x y + orbitDist (Γ := Γ) y z := by
  have h1 : ∀ g : Γ, orbitDist (Γ := Γ) x z - dist x (g • y) ≤ orbitDist (Γ := Γ) y z := by
    intro g
    apply le_ciInf
    intro h
    have htri : orbitDist (Γ := Γ) x z ≤ dist x (g • y) + dist y (h • z) := by
      calc orbitDist (Γ := Γ) x z ≤ dist x ((g * h) • z) := orbitDist_le x z (g * h)
        _ = dist x (g • (h • z)) := by rw [mul_smul]
        _ ≤ dist x (g • y) + dist (g • y) (g • (h • z)) := dist_triangle _ _ _
        _ = dist x (g • y) + dist y (h • z) := by rw [hiso]
    linarith
  have h2 : orbitDist (Γ := Γ) x z - orbitDist (Γ := Γ) y z ≤ orbitDist (Γ := Γ) x y := by
    apply le_ciInf
    intro g
    linarith [h1 g]
  linarith

end OrbitMetric

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_250532.main := by
  intro M Γ _ _ _ hiso hsep
  let d : MulAction.orbitRel.Quotient Γ M → MulAction.orbitRel.Quotient Γ M → ℝ :=
    Quotient.lift₂ (orbitDist (Γ := Γ)) (by
      rintro x₁ y₁ x₂ y₂ ⟨a, rfl⟩ ⟨b, rfl⟩
      rw [orbitDist_smul_left hiso a x₂ (b • y₂), orbitDist_smul_right b x₂ y₂])
  refine ⟨d, ?_, ?_, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro u
    induction u using Quotient.ind
    exact orbitDist_self _
  · intro u v
    induction u using Quotient.ind
    induction v using Quotient.ind
    exact orbitDist_nonneg _ _
  · intro u v
    induction u using Quotient.ind
    induction v using Quotient.ind
    exact orbitDist_comm hiso _ _
  · intro u v w
    induction u using Quotient.ind
    induction v using Quotient.ind
    induction w using Quotient.ind
    exact orbitDist_triangle hiso _ _ _
  · intro x
    obtain ⟨r, hr_pos, hr⟩ := hsep x
    refine ⟨r / 4, by linarith, ?_, ?_⟩
    · intro y hy z hz
      rw [Metric.mem_ball] at hy hz
      change orbitDist (Γ := Γ) y z = dist y z
      apply le_antisymm
      · simpa using orbitDist_le (Γ := Γ) y z 1
      · apply le_ciInf
        intro g
        by_cases hg : g = 1
        · subst hg
          simp
        · have hgx : r ≤ dist (g • x) x := hr g hg
          have htri1 : dist (g • x) x ≤ dist (g • x) (g • z) + dist (g • z) y + dist y x := by
            calc dist (g • x) x ≤ dist (g • x) y + dist y x := dist_triangle _ _ _
              _ ≤ dist (g • x) (g • z) + dist (g • z) y + dist y x := by
                gcongr
                exact dist_triangle _ _ _
          have hgz : dist (g • x) (g • z) = dist x z := hiso g x z
          have hyz : dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
          rw [dist_comm x z] at hgz hyz
          rw [dist_comm (g • z) y] at htri1
          linarith
    · intro w
      induction w using Quotient.ind with
      | _ z =>
        change orbitDist (Γ := Γ) x z < r / 4 ↔
          ∃ y ∈ Metric.ball x (r / 4),
            Quotient.mk (MulAction.orbitRel Γ M) y = Quotient.mk (MulAction.orbitRel Γ M) z
        constructor
        · intro hlt
          obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt hlt
          refine ⟨g • z, ?_, Quotient.sound ⟨g, rfl⟩⟩
          rw [Metric.mem_ball, dist_comm]
          exact hg
        · rintro ⟨y, hy, hyz⟩
          obtain ⟨g, hg⟩ := Quotient.exact hyz
          have hlt : dist x y < r / 4 := by
            rw [Metric.mem_ball, dist_comm] at hy
            exact hy
          calc orbitDist (Γ := Γ) x z ≤ dist x (g • z) := orbitDist_le x z g
            _ = dist x y := congrArg (dist x) hg
            _ < r / 4 := hlt
