import OMAStatements.S_mo_208235
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_208235
open scoped unitInterval

private noncomputable def p0x (t : I) : ℝ :=
  if (t : ℝ) ≤ 1 / 2 then 0 else 2 * (t : ℝ) - 1

private noncomputable def p0y (t : I) : ℝ :=
  if (t : ℝ) ≤ 1 / 2 then 2 * (t : ℝ) else 1

private noncomputable def p1x (t : I) : ℝ :=
  if (t : ℝ) ≤ 1 / 2 then 2 * (t : ℝ) else 1

private noncomputable def p1y (t : I) : ℝ :=
  if (t : ℝ) ≤ 1 / 2 then 0 else 2 * (t : ℝ) - 1

private theorem continuous_p0x : Continuous p0x := by
  unfold p0x
  refine Continuous.if_le continuous_const
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
    continuous_subtype_val continuous_const ?_
  intro t ht
  linarith

private theorem continuous_p0y : Continuous p0y := by
  unfold p0y
  refine Continuous.if_le
    (continuous_const.mul continuous_subtype_val) continuous_const
    continuous_subtype_val continuous_const ?_
  intro t ht
  linarith

private theorem continuous_p1x : Continuous p1x := by
  unfold p1x
  refine Continuous.if_le
    (continuous_const.mul continuous_subtype_val) continuous_const
    continuous_subtype_val continuous_const ?_
  intro t ht
  linarith

private theorem continuous_p1y : Continuous p1y := by
  unfold p1y
  refine Continuous.if_le continuous_const
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
    continuous_subtype_val continuous_const ?_
  intro t ht
  linarith

private theorem p0x_mem (t : I) : p0x t ∈ I := by
  unfold p0x
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

private theorem p0y_mem (t : I) : p0y t ∈ I := by
  unfold p0y
  split_ifs with h
  · exact ⟨by linarith [t.2.1], by linarith⟩
  · exact ⟨zero_le_one, le_rfl⟩

private theorem p1x_mem (t : I) : p1x t ∈ I := by
  unfold p1x
  split_ifs with h
  · exact ⟨by linarith [t.2.1], by linarith⟩
  · exact ⟨zero_le_one, le_rfl⟩

private theorem p1y_mem (t : I) : p1y t ∈ I := by
  unfold p1y
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

private theorem convex_mem (u : I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (1 - (u : ℝ)) * a + (u : ℝ) * b ∈ I := by
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  exact ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩

private theorem gottlieb_comm {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : C(I × X, X))
    (h0 : ∀ x : X, H (0, x) = x) (h1 : ∀ x : X, H (1, x) = x)
    (γ : Path x₀ x₀) :
    Path.Homotopic (γ.trans (evalLoop x₀ H h0 h1)) ((evalLoop x₀ H h0 h1).trans γ) := by
  let sx : I × I → I := fun ut =>
    ⟨(1 - (ut.1 : ℝ)) * p0x ut.2 + (ut.1 : ℝ) * p1x ut.2,
      convex_mem ut.1 (p0x_mem ut.2) (p1x_mem ut.2)⟩
  let sy : I × I → I := fun ut =>
    ⟨(1 - (ut.1 : ℝ)) * p0y ut.2 + (ut.1 : ℝ) * p1y ut.2,
      convex_mem ut.1 (p0y_mem ut.2) (p1y_mem ut.2)⟩
  have hsx_cont : Continuous sx := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_p0x.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_p1x.comp continuous_snd))
  have hsy_cont : Continuous sy := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_p0y.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_p1y.comp continuous_snd))
  refine Nonempty.intro
    { toFun := fun ut => H (sx ut, γ (sy ut))
      continuous_toFun := H.continuous.comp (hsx_cont.prodMk (γ.continuous.comp hsy_cont))
      map_zero_left := fun t => by
        change H (sx (0, t), γ (sy (0, t))) = (γ.trans (evalLoop x₀ H h0 h1)) t
        have hxs : sx (0, t) = ⟨p0x t, p0x_mem t⟩ := by
          ext; simp [sx]
        have hys : sy (0, t) = ⟨p0y t, p0y_mem t⟩ := by
          ext; simp [sy]
        rw [hxs, hys, Path.trans_apply]
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [dif_pos ht]
          have hx0 : (⟨p0x t, p0x_mem t⟩ : I) = 0 := by ext; change p0x t = 0; unfold p0x; rw [if_pos ht]
          have hy0 : (⟨p0y t, p0y_mem t⟩ : I) = ⟨2 * (t : ℝ), by exact ⟨by linarith [t.2.1], by linarith⟩⟩ := by
            ext; change p0y t = 2 * (t : ℝ); unfold p0y; rw [if_pos ht]
          rw [hx0, hy0, h0]
        · rw [dif_neg ht]
          have hx1 : (⟨p0x t, p0x_mem t⟩ : I) = ⟨2 * (t : ℝ) - 1, by exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ := by
            ext; change p0x t = 2 * (t : ℝ) - 1; unfold p0x; rw [if_neg ht]
          have hy1 : (⟨p0y t, p0y_mem t⟩ : I) = 1 := by ext; change p0y t = 1; unfold p0y; rw [if_neg ht]
          rw [hx1, hy1, γ.target]
          rfl
      map_one_left := fun t => by
        change H (sx (1, t), γ (sy (1, t))) = ((evalLoop x₀ H h0 h1).trans γ) t
        have hxs : sx (1, t) = ⟨p1x t, p1x_mem t⟩ := by
          ext; simp [sx]
        have hys : sy (1, t) = ⟨p1y t, p1y_mem t⟩ := by
          ext; simp [sy]
        rw [hxs, hys, Path.trans_apply]
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [dif_pos ht]
          have hx0 : (⟨p1x t, p1x_mem t⟩ : I) = ⟨2 * (t : ℝ), by exact ⟨by linarith [t.2.1], by linarith⟩⟩ := by
            ext; change p1x t = 2 * (t : ℝ); unfold p1x; rw [if_pos ht]
          have hy0 : (⟨p1y t, p1y_mem t⟩ : I) = 0 := by ext; change p1y t = 0; unfold p1y; rw [if_pos ht]
          rw [hx0, hy0, γ.source]
          rfl
        · rw [dif_neg ht]
          have hx1 : (⟨p1x t, p1x_mem t⟩ : I) = 1 := by ext; change p1x t = 1; unfold p1x; rw [if_neg ht]
          have hy1 : (⟨p1y t, p1y_mem t⟩ : I) = ⟨2 * (t : ℝ) - 1, by exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ := by
            ext; change p1y t = 2 * (t : ℝ) - 1; unfold p1y; rw [if_neg ht]
          rw [hx1, hy1, h1]
      prop' := fun u t ht => by
        rcases ht with rfl | rfl
        · have hx0 : sx (u, 0) = 0 := by
            ext; simp [sx, p0x, p1x]
          have hy0 : sy (u, 0) = 0 := by
            ext; simp [sy, p0y, p1y]
          show H (sx (u, 0), γ (sy (u, 0))) = (γ.trans (evalLoop x₀ H h0 h1)) 0
          rw [hx0, hy0, γ.source, h0, Path.source]
        · have hx1 : sx (u, 1) = 1 := by
            ext; simp [sx, p0x, p1x]; norm_num
          have hy1 : sy (u, 1) = 1 := by
            ext; simp [sy, p0y, p1y]; norm_num
          show H (sx (u, 1), γ (sy (u, 1))) = (γ.trans (evalLoop x₀ H h0 h1)) 1
          rw [hx1, hy1, γ.target, h1, Path.target] }

private theorem gottlieb_center {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : C(I × X, X))
    (h0 : ∀ x : X, H (0, x) = x) (h1 : ∀ x : X, H (1, x) = x) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (evalLoop x₀ H h0 h1)) ∈
      Subgroup.center (FundamentalGroup X x₀) := by
  rw [Subgroup.mem_center_iff]
  intro g
  refine Quotient.inductionOn' g (fun γ => ?_)
  exact Quotient.sound (gottlieb_comm x₀ H h0 h1 γ).symm

theorem OMA.solution : type_of% @OMA.S_mo_208235.main := by
  refine ⟨fun x₀ H h0 h1 => gottlieb_center x₀ H h0 h1, ?_⟩
  intro X _ x₀ hbot H h0 h1
  have hmem := gottlieb_center x₀ H h0 h1
  rw [hbot] at hmem
  exact Subgroup.mem_bot.mp hmem
