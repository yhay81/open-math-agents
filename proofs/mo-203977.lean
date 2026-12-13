import OMAStatements.S_mo_203977

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_203977.main := by
  intro Γ X E _ _ _ _ μ hmp
  let π : Γ → (Lp E 2 μ →+ Lp E 2 μ) :=
    fun g => Lp.compMeasurePreserving (g⁻¹ • ·) (hmp g⁻¹)
  refine ⟨π, ?_, ?_, ?_, ?_, ?_⟩
  · intro g f
    exact Lp.coeFn_compMeasurePreserving f (hmp g⁻¹)
  · intro g f
    exact Lp.norm_compMeasurePreserving f (hmp g⁻¹)
  · intro g
    have : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
    exact Lp.isometry_compMeasurePreserving (hmp g⁻¹)
  · intro f
    apply Lp.ext
    have h1 : (π 1 f : X → E) =ᵐ[μ] fun x => f ((1 : Γ)⁻¹ • x) :=
      Lp.coeFn_compMeasurePreserving f (hmp 1⁻¹)
    filter_upwards [h1] with x hx
    simpa [inv_one, one_smul] using hx
  · intro g h f
    apply Lp.ext
    have h1 : (π (g * h) f : X → E) =ᵐ[μ] fun x => f ((g * h)⁻¹ • x) :=
      Lp.coeFn_compMeasurePreserving f (hmp (g * h)⁻¹)
    have h2 : (π g (π h f) : X → E) =ᵐ[μ] fun x => (π h f) (g⁻¹ • x) :=
      Lp.coeFn_compMeasurePreserving (π h f) (hmp g⁻¹)
    have h3 : (π h f : X → E) =ᵐ[μ] fun x => f (h⁻¹ • x) :=
      Lp.coeFn_compMeasurePreserving f (hmp h⁻¹)
    have h3' : (fun x => (π h f) (g⁻¹ • x)) =ᵐ[μ] fun x => f (h⁻¹ • (g⁻¹ • x)) :=
      (hmp g⁻¹).quasiMeasurePreserving.ae_eq_comp h3
    filter_upwards [h1, h2, h3'] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, mul_inv_rev, mul_smul]
