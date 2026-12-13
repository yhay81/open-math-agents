import OMAStatements.S_mo_398376

theorem OMA.solution : type_of% @OMA.S_mo_398376.main := by
  intro H _
  let act : H → (H ⊕ ℕ ≃ H ⊕ ℕ) := fun h => Equiv.sumCongr (Equiv.mulLeft h) (Equiv.refl ℕ)
  have hmem : ∀ (h : H) (f : lp (fun _ : H ⊕ ℕ => ℂ) 2),
      Memℓp (fun x => f ((act h).symm x)) 2 := by
    intro h f
    have hp0 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff hp0]
    exact (Equiv.summable_iff (act h).symm).mpr ((memℓp_gen_iff hp0).mp f.2)
  let π : H → (lp (fun _ : H ⊕ ℕ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : H ⊕ ℕ => ℂ) 2) := fun h =>
    { toFun := fun f => ⟨fun x => f ((act h).symm x), hmem h f⟩
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl
      norm_map' := fun f => by
        have hp0 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        rw [lp.norm_eq_tsum_rpow hp0, lp.norm_eq_tsum_rpow hp0]
        congr 1
        exact Equiv.tsum_eq (act h).symm (fun x => ‖f x‖ ^ (2 : ENNReal).toReal) }
  refine ⟨π, ?_, ?_, ?_, ?_, ?_⟩
  · intro h f x; rfl
  · intro h f n; rfl
  · intro f
    ext x
    cases x with
    | inl y => show f (Sum.inl (1⁻¹ * y)) = f (Sum.inl y); rw [inv_one, one_mul]
    | inr n => rfl
  · intro g h f
    ext x
    cases x with
    | inl y =>
      show f (Sum.inl ((g * h)⁻¹ * y)) = f (Sum.inl (h⁻¹ * (g⁻¹ * y)))
      rw [mul_inv_rev, mul_assoc]
    | inr n => rfl
  · let VH : Submodule ℂ (lp (fun _ : H ⊕ ℕ => ℂ) 2) :=
      { carrier := {f | ∀ n : ℕ, f (Sum.inr n) = 0}
        add_mem' := fun hf hg n => by simp [hf n, hg n]
        zero_mem' := fun _ => rfl
        smul_mem' := fun c _ hf n => by simp [hf n] }
    let VN : Submodule ℂ (lp (fun _ : H ⊕ ℕ => ℂ) 2) :=
      { carrier := {f | ∀ x : H, f (Sum.inl x) = 0}
        add_mem' := fun hf hg x => by simp [hf x, hg x]
        zero_mem' := fun _ => rfl
        smul_mem' := fun c _ hf x => by simp [hf x] }
    refine ⟨VH, VN, ?_, ?_, ?_⟩
    · intro f hf g hg
      rw [lp.inner_eq_tsum]
      have h0 : (fun x : H ⊕ ℕ => inner ℂ (f x) (g x)) = 0 := by
        funext x
        cases x with
        | inl y => simp [hg y]
        | inr n => simp [hf n]
      rw [h0]
      exact tsum_zero
    · intro h
      refine ⟨fun f hf n => hf n, fun g hg => ?_⟩
      ext x
      cases x with
      | inl y => show g (Sum.inl (h⁻¹ * y)) = g (Sum.inl y); rw [hg _, hg _]
      | inr n => rfl
    · intro f
      have hp0 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have hf_sum : Summable (fun x : H ⊕ ℕ => ‖f x‖ ^ (2 : ENNReal).toReal) :=
        (memℓp_gen_iff hp0).mp f.2
      let fH_fun : H ⊕ ℕ → ℂ := fun x => match x with | Sum.inl y => f (Sum.inl y) | Sum.inr _ => 0
      let fN_fun : H ⊕ ℕ → ℂ := fun x => match x with | Sum.inl _ => 0 | Sum.inr n => f (Sum.inr n)
      have hfH_mem : Memℓp fH_fun 2 := by
        rw [memℓp_gen_iff hp0]
        refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun x => ?_) hf_sum
        cases x with
        | inl y => exact le_rfl
        | inr n => simp [fH_fun, Real.zero_rpow hp0.ne']
      have hfN_mem : Memℓp fN_fun 2 := by
        rw [memℓp_gen_iff hp0]
        refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun x => ?_) hf_sum
        cases x with
        | inl y => simp [fN_fun, Real.zero_rpow hp0.ne']
        | inr n => exact le_rfl
      refine ⟨⟨fH_fun, hfH_mem⟩, fun _ => rfl, ⟨fN_fun, hfN_mem⟩, fun _ => rfl, ?_⟩
      ext x
      cases x with
      | inl y => show f (Sum.inl y) = f (Sum.inl y) + 0; simp
      | inr n => show f (Sum.inr n) = 0 + f (Sum.inr n); simp
