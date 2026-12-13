import OMAStatements.S_mo_306250

-- Problem: Gelfand's criterion for K-bi-invariant convolution (MathOverflow 306250)
-- Upstream: statements/mo-306250.lean (OMA.S_mo_306250.main)
-- Credit: @yhay81

open OMA.S_mo_306250

private def mulLeftEquiv {G : Type} [Group G] (a : G) : G ≃ G where
  toFun y := a * y
  invFun y := a⁻¹ * y
  left_inv y := by simp
  right_inv y := by simp

theorem OMA.solution : type_of% @OMA.S_mo_306250.main := by
  intro G _ _ K R _
  have hconv_bi : ∀ f h : G → R, IsBiInvariant K f → IsBiInvariant K h →
      IsBiInvariant K (conv f h) := by
    intro f h hf hh k₁ k₂ x
    unfold conv
    refine (Fintype.sum_equiv (mulLeftEquiv k₁.val) _ _ fun y => ?_).symm
    have hf1 : f (k₁.val * y) = f y := by
      simpa [mul_one] using hf k₁ 1 y
    have hh1 : h (y⁻¹ * x * k₂.val) = h (y⁻¹ * x) := by
      simpa [one_mul] using hh 1 k₂ (y⁻¹ * x)
    have harg : (k₁.val * y)⁻¹ * (k₁.val * x * k₂.val) = y⁻¹ * x * k₂.val := by
      simp [mul_assoc]
    change f y * h (y⁻¹ * x) = f (k₁.val * y) * h ((k₁.val * y)⁻¹ * (k₁.val * x * k₂.val))
    rw [harg, hf1, hh1]
  refine ⟨fun f h hf hh => ⟨fun k₁ k₂ g => by dsimp only; rw [hf k₁ k₂ g, hh k₁ k₂ g],
    fun r k₁ k₂ g => by dsimp only; rw [hf k₁ k₂ g], hconv_bi f h hf hh⟩, ?_⟩
  intro hinv f h hf hh
  have heven : ∀ φ : G → R, IsBiInvariant K φ → ∀ g : G, φ g⁻¹ = φ g := by
    intro φ hφ g
    obtain ⟨k₁, k₂, hgk⟩ := hinv g
    rw [hgk, hφ k₁ k₂ g]
  funext x
  have h1 : conv f h x = conv f h x⁻¹ := (heven (conv f h) (hconv_bi f h hf hh) x).symm
  rw [h1]
  unfold conv
  calc
    ∑ y : G, f y * h (y⁻¹ * x⁻¹)
        = ∑ y : G, h (x * y) * f y⁻¹ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_comm, ← heven f hf y, ← heven h hh (x * y), mul_inv_rev]
    _ = ∑ z : G, h z * f (z⁻¹ * x) := by
          refine Fintype.sum_equiv (mulLeftEquiv x) _ _ fun y => ?_
          change h (x * y) * f y⁻¹ = h (x * y) * f ((x * y)⁻¹ * x)
          have harg : (x * y)⁻¹ * x = y⁻¹ := by simp [mul_assoc]
          rw [harg]
