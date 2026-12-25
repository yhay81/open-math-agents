import OMAStatements.S_mo_299314
import Mathlib

open OMA.S_mo_299314

theorem OMA.solution : type_of% @OMA.S_mo_299314.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B F _
    exact ⟨fun b => ⟨Homeomorph.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩⟩
  · intro B U X _ F _ e he
    refine ⟨fun b₁ b₂ => ?_, fun e' b₁ b₂ => ⟨(e' b₁).symm.trans (e' b₂)⟩⟩
    let toX : ∀ u : U, F u.1 → X := fun u y => (e.symm ⟨u, y⟩).2
    let fromX : ∀ u : U, X → F u.1 := fun u x =>
      cast (congrArg (fun u' : U => F u'.1) (he u x)) (e (u, x)).2
    have h1 : ∀ u x, toX u (fromX u x) = x := fun u x => by
      dsimp only [toX, fromX]
      have hpair : ∀ (p : Σ b : U, F b.1) (hp : p.1 = u),
          (⟨u, cast (congrArg (fun u' : U => F u'.1) hp) p.2⟩ : Σ b : U, F b.1) = p :=
        fun ⟨_, _⟩ hp => by subst hp; rfl
      rw [hpair (e (u, x)) (he u x), e.symm_apply_apply]
    have h2 : ∀ u y, fromX u (toX u y) = y := fun u y => by
      dsimp only [toX, fromX]
      have happ : e (u, (e.symm ⟨u, y⟩).2) = ⟨u, y⟩ := by
        have hfst : (e.symm ⟨u, y⟩).1 = u := by
          have := he (e.symm ⟨u, y⟩).1 (e.symm ⟨u, y⟩).2
          rw [e.apply_symm_apply] at this
          exact this.symm
        calc e (u, (e.symm ⟨u, y⟩).2)
            = e (e.symm ⟨u, y⟩) := by
              congr 1; exact Prod.ext hfst.symm rfl
          _ = ⟨u, y⟩ := e.apply_symm_apply _
      have hcast : ∀ (p : Σ b : U, F b.1) (hp : p.1 = u) (y : F u.1),
          p = ⟨u, y⟩ → cast (congrArg (fun u' : U => F u'.1) hp) p.2 = y :=
        fun ⟨_, _⟩ hp _ hpeq => by subst hp; cases hpeq; rfl
      exact hcast _ (he u (e.symm ⟨u, y⟩).2) y happ
    exact ⟨{
      toFun := fun y => fromX b₂ (toX b₁ y)
      invFun := fun y => fromX b₁ (toX b₂ y)
      left_inv := fun y => by dsimp only; rw [h1, h2]
      right_inv := fun y => by dsimp only; rw [h1, h2]
    }, trivial⟩
  · intro B _ _ F _ hopen b₁ b₂
    let S : Set B := {b' : B | SameTopType F b₁ b'}
    have hSopen : IsOpen S := hopen b₁
    have hSclosed : IsClosed S := by
      rw [← isOpen_compl_iff]
      rw [isOpen_iff_forall_mem_open]
      intro b hb
      refine ⟨{b' : B | SameTopType F b b'}, fun b' hb' hmem => hb ?_, hopen b, ⟨Homeomorph.refl _⟩⟩
      exact ⟨(Classical.choice hmem).trans (Classical.choice hb').symm⟩
    have hne : S.Nonempty := ⟨b₁, ⟨Homeomorph.refl _⟩⟩
    have hclopen : IsClopen S := ⟨hSclosed, hSopen⟩
    have huniv : S = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hne.ne_empty
    have hmem : b₂ ∈ S := by rw [huniv]; trivial
    exact hmem
  · have hconn0 : IsConnected (Set.univ : Set (conicFiber 0)) := by
      refine ⟨⟨⟨(0, 0), by norm_num⟩, Set.mem_univ _⟩, ?_⟩
      have hjoin : ∀ p : conicFiber 0, Joined p ⟨(0, 0), by norm_num⟩ := fun ⟨⟨x, y⟩, hxy⟩ => by
        rcases mul_eq_zero.mp hxy with hx | hy
        · exact ⟨{
            toFun := fun t => ⟨(0, (1 - (t : ℝ)) * y), by simp⟩
            continuous_toFun := Continuous.subtype_mk
              (continuous_const.prodMk ((continuous_const.sub continuous_subtype_val).mul continuous_const))
              (fun _ => by simp)
            source' := by apply Subtype.ext; ext <;> simp; exact hx.symm
            target' := by apply Subtype.ext; ext <;> simp
          }⟩
        · exact ⟨{
            toFun := fun t => ⟨((1 - (t : ℝ)) * x, 0), by simp⟩
            continuous_toFun := Continuous.subtype_mk
              (((continuous_const.sub continuous_subtype_val).mul continuous_const).prodMk continuous_const)
              (fun _ => by simp)
            source' := by apply Subtype.ext; ext <;> simp; exact hy.symm
            target' := by apply Subtype.ext; ext <;> simp
          }⟩
      have hpc : IsPathConnected (Set.univ : Set (conicFiber 0)) :=
        ⟨⟨(0, 0), by norm_num⟩, Set.mem_univ _, fun p _ =>
          let ⟨γ⟩ := (hjoin p).symm
          ⟨γ, fun _ => Set.mem_univ _⟩⟩
      exact hpc.isConnected.isPreconnected
    have hnotconn1 : ¬ IsConnected (Set.univ : Set (conicFiber 1)) := by
      intro hconn
      let U : Set (conicFiber 1) := {p | 0 < p.1.1}
      let V : Set (conicFiber 1) := {p | p.1.1 < 0}
      have hUopen : IsOpen U := isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
      have hVopen : IsOpen V := isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
      have hcov : (Set.univ : Set (conicFiber 1)) ⊆ U ∪ V := by
        intro ⟨⟨x, y⟩, hxy⟩ _
        have hx0 : x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hxy; norm_num at hxy
        exact (lt_or_gt_of_ne hx0).symm
      have hUne : ((Set.univ : Set (conicFiber 1)) ∩ U).Nonempty :=
        ⟨⟨(1, 1), by norm_num⟩, Set.mem_univ _, by norm_num [U]⟩
      have hVne : ((Set.univ : Set (conicFiber 1)) ∩ V).Nonempty :=
        ⟨⟨(-1, -1), by norm_num⟩, Set.mem_univ _, by norm_num [V]⟩
      obtain ⟨p, _, hpU, hpV⟩ := hconn.isPreconnected U V hUopen hVopen hcov hUne hVne
      have h1 : 0 < p.1.1 := hpU
      have h2 : p.1.1 < 0 := hpV
      linarith
    refine ⟨hconn0, hnotconn1, ?_⟩
    rintro ⟨e⟩
    apply hnotconn1
    have hconnImg := hconn0.image e e.continuous.continuousOn
    rwa [Set.image_univ, e.surjective.range_eq] at hconnImg
