import OMAStatements.S_mo_298403
import Mathlib

open Real

namespace MO298403

private lemma exp_int_mul (m : ℤ) (x : ℝ) : Circle.exp (m * x) = Circle.exp x ^ m := by
  apply Subtype.ext
  rw [Circle.coe_exp, Circle.coe_zpow, Circle.coe_exp]
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma flow_rational (b : ℝ) (hb : b ≠ 0) (m n : ℤ) (hn : n ≠ 0)
    (hbn : b ^ 2 = (m : ℝ) / n) (t : ℝ) :
    (Circle.exp (b * t), Circle.exp (t / b)) =
      (Circle.exp (t / (b * n)) ^ m, Circle.exp (t / (b * n)) ^ n) := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have h1 : b * t = (m : ℝ) * (t / (b * n)) := by
    have hbb : b ^ 2 * (n : ℝ) = (m : ℝ) := by
      rw [hbn]; field_simp [hn']
    field_simp [hb, hn']
    calc b ^ 2 * t * (n : ℝ) = (b ^ 2 * (n : ℝ)) * t := by ring
      _ = (m : ℝ) * t := by rw [hbb]
      _ = t * (m : ℝ) := by ring
  have h2 : t / b = (n : ℝ) * (t / (b * n)) := by
    field_simp [hb, hn']
  refine Prod.ext ?_ ?_
  · rw [h1, exp_int_mul]
  · rw [h2, exp_int_mul]

private lemma exp_zsmul_dense (α : ℝ) (hα : Irrational α) :
    DenseRange (fun n : ℤ => Circle.exp (2 * π * (n * α))) := by
  have h1 : DenseRange (fun n : ℤ => (n • α : AddCircle (1 : ℝ))) := by
    rw [AddCircle.denseRange_zsmul_coe_iff]
    simpa using hα
  have hcont : Continuous (AddCircle.toCircle (T := (1 : ℝ))) := by
    refine continuous_coinduced_dom.mpr ?_
    change Continuous fun x : ℝ => AddCircle.toCircle (T := (1 : ℝ)) x
    simp_rw [AddCircle.toCircle_apply_mk]
    exact continuous_induced_rng.mpr
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const))
  have hsurj : Function.Surjective (AddCircle.toCircle (T := (1 : ℝ))) := by
    intro u
    obtain ⟨θ, _, hθ⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ u)
    refine ⟨((θ / (2 * π) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    rw [AddCircle.toCircle_apply_mk]
    have hpi : 2 * π ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have : 2 * π / 1 * (θ / (2 * π)) = θ := by field_simp [hpi]
    rw [this]; exact hθ
  have hcomp : DenseRange (fun n : ℤ => AddCircle.toCircle (T := (1 : ℝ)) (n • α)) :=
    hsurj.denseRange.comp h1 hcont
  convert hcomp using 1
  ext n
  rw [← QuotientAddGroup.mk_zsmul, AddCircle.toCircle_apply_mk]
  simp [zsmul_eq_mul]

private lemma dense_flow_iff (b : ℝ) (hb : b ≠ 0) :
    DenseRange (fun t : ℝ => (Circle.exp (b * t), Circle.exp (t / b))) ↔ Irrational (b ^ 2) := by
  constructor
  · intro hd hrat
    rcases hrat with ⟨q, hq⟩
    have hbn : b ^ 2 = (q.num : ℝ) / (q.den : ℤ) := by
      rw [← hq]; simpa using (Rat.cast_def q)
    have hn : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.pos.ne'
    let S : Set (Circle × Circle) := {p | p.1 ^ (q.den : ℤ) = p.2 ^ q.num}
    have hS_closed : IsClosed S :=
      isClosed_eq ((continuous_fst).zpow _) ((continuous_snd).zpow _)
    have hsub : Set.range (fun t : ℝ => (Circle.exp (b * t), Circle.exp (t / b))) ⊆ S := by
      rintro _ ⟨t, rfl⟩
      simp only [S, Set.mem_ofPred_eq]
      have hfr := flow_rational b hb q.num q.den hn hbn t
      have hfst : Circle.exp (b * t) = Circle.exp (t / (b * q.den)) ^ q.num :=
        congrArg Prod.fst hfr
      have hsnd : Circle.exp (t / b) = Circle.exp (t / (b * q.den)) ^ (q.den : ℤ) :=
        congrArg Prod.snd hfr
      rw [hfst, hsnd, ← zpow_mul, ← zpow_mul]
      congr 1
      ring
    have hmem : (Circle.exp (π / (q.den : ℝ)), (1 : Circle)) ∈ S :=
      hS_closed.closure_subset_iff.mpr hsub (hd _)
    simp only [S, Set.mem_ofPred_eq, one_zpow] at hmem
    have hdeg : ((q.den : ℤ) : ℝ) * (π / (q.den : ℝ)) = π := by
      have hd0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      simp only [Int.cast_natCast]
      field_simp [hd0]
    rw [← exp_int_mul, hdeg] at hmem
    have hval : ((Circle.exp π : Circle) : ℂ) = 1 := congrArg Subtype.val hmem
    rw [Circle.coe_exp, Complex.exp_pi_mul_I] at hval
    norm_num at hval
  · intro hirr
    rw [denseRange_iff_closure_range]
    ext ⟨u, v⟩
    simp only [Set.mem_univ, iff_true]
    obtain ⟨x, _, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ u)
    obtain ⟨y, _, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ v)
    have hdz := exp_zsmul_dense (b ^ 2) hirr
    let g : Circle → Circle × Circle := fun z => (z * Circle.exp (b ^ 2 * y), Circle.exp y)
    have hg_cont : Continuous g :=
      (continuous_id.mul continuous_const).prodMk continuous_const
    have htarget : g (Circle.exp x * (Circle.exp (b ^ 2 * y))⁻¹) =
        (Circle.exp x, Circle.exp y) := by
      simp [g]
    have hcl : g (Circle.exp x * (Circle.exp (b ^ 2 * y))⁻¹) ∈
        closure (g '' Set.range (fun n : ℤ => Circle.exp (2 * π * (n * b ^ 2)))) :=
      image_closure_subset_closure_image hg_cont ⟨_, hdz _, rfl⟩
    rw [htarget] at hcl
    refine closure_mono ?_ hcl
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨b * (y + 2 * π * n), ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [g, ← Circle.exp_add]
      congr 1
      ring
    · simp only [g]
      have : b * (y + 2 * π * n) / b = y + 2 * π * n := by field_simp [hb]
      rw [this, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]

private lemma torus_actions (b : ℝ) (hb : b ≠ 0) (hirr : Irrational (b ^ 2)) :
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] [MulAction (Circle × Circle) X]
      [ContinuousSMul (Circle × Circle) X],
      (∀ L : Set X, IsClosed L →
        (∀ t : ℝ, ∀ x ∈ L, (Circle.exp (b * t), Circle.exp (t / b)) • x ∈ L) →
        ∀ g : Circle × Circle, ∀ x ∈ L, g • x ∈ L) ∧
      (∀ x : X, (∀ t : ℝ, (Circle.exp (b * t), Circle.exp (t / b)) • x = x) →
        ∀ g : Circle × Circle, g • x = x) ∧
      (∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] (f : X → Z), Continuous f →
        (∀ (t : ℝ) (x : X), f ((Circle.exp (b * t), Circle.exp (t / b)) • x) = f x) →
        ∀ (g : Circle × Circle) (x : X), f (g • x) = f x)) ∧
    (∀ L : Set (ℂ × ℂ × ℂ), IsClosed L →
      (∀ t : ℝ, ∀ z ∈ L,
        ((Circle.exp (b * t) : ℂ) * z.1, (Circle.exp (t / b) : ℂ) * z.2.1,
          (Circle.exp (-(b + 1 / b) * t) : ℂ) * z.2.2) ∈ L) →
      ∀ u v : Circle, ∀ z ∈ L,
        ((u : ℂ) * z.1, (v : ℂ) * z.2.1, ((u * v)⁻¹ : Circle) * z.2.2) ∈ L) := by
  have hd : DenseRange (fun t : ℝ => (Circle.exp (b * t), Circle.exp (t / b))) :=
    (dense_flow_iff b hb).mpr hirr
  have h1 : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [MulAction (Circle × Circle) X]
      [ContinuousSMul (Circle × Circle) X],
      (∀ L : Set X, IsClosed L →
        (∀ t : ℝ, ∀ x ∈ L, (Circle.exp (b * t), Circle.exp (t / b)) • x ∈ L) →
        ∀ g : Circle × Circle, ∀ x ∈ L, g • x ∈ L) ∧
      (∀ x : X, (∀ t : ℝ, (Circle.exp (b * t), Circle.exp (t / b)) • x = x) →
        ∀ g : Circle × Circle, g • x = x) ∧
      (∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] (f : X → Z), Continuous f →
        (∀ (t : ℝ) (x : X), f ((Circle.exp (b * t), Circle.exp (t / b)) • x) = f x) →
        ∀ (g : Circle × Circle) (x : X), f (g • x) = f x) := by
    intro X _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro L hL hinv g x hx
      have hcl : IsClosed {h : Circle × Circle | h • x ∈ L} :=
        hL.preimage (continuous_id.smul continuous_const)
      have hsub : Set.range (fun t : ℝ => (Circle.exp (b * t), Circle.exp (t / b))) ⊆
          {h : Circle × Circle | h • x ∈ L} := by
        rintro _ ⟨t, rfl⟩; exact hinv t x hx
      exact hcl.closure_subset_iff.mpr hsub (hd g)
    · intro x hfix g
      have hcl : IsClosed {h : Circle × Circle | h • x = x} :=
        isClosed_eq (continuous_id.smul continuous_const) continuous_const
      have hsub : Set.range (fun t : ℝ => (Circle.exp (b * t), Circle.exp (t / b))) ⊆
          {h : Circle × Circle | h • x = x} := by
        rintro _ ⟨t, rfl⟩; exact hfix t
      exact hcl.closure_subset_iff.mpr hsub (hd g)
    · intro Z _ _ f hf hinv g x
      have hcl : IsClosed {h : Circle × Circle | f (h • x) = f x} :=
        isClosed_eq (hf.comp (continuous_id.smul continuous_const)) continuous_const
      have hsub : Set.range (fun t : ℝ => (Circle.exp (b * t), Circle.exp (t / b))) ⊆
          {h : Circle × Circle | f (h • x) = f x} := by
        rintro _ ⟨t, rfl⟩; exact hinv t x
      exact hcl.closure_subset_iff.mpr hsub (hd g)
  refine ⟨h1, ?_⟩
  intro L hL hinv u v z hz
  let act : MulAction (Circle × Circle) (ℂ × ℂ × ℂ) := {
    smul := fun g w => ((g.1 : ℂ) * w.1, (g.2 : ℂ) * w.2.1, ((g.1 * g.2)⁻¹ : Circle) * w.2.2)
    one_smul := fun w => by
      refine Prod.ext (by change (1 : ℂ) * w.1 = w.1; simp)
        (Prod.ext (by change (1 : ℂ) * w.2.1 = w.2.1; simp)
          (by change (((1 * 1)⁻¹ : Circle) : ℂ) * w.2.2 = w.2.2; simp))
    mul_smul := fun g h w => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change ((g.1 * h.1 : Circle) : ℂ) * w.1 = (g.1 : ℂ) * ((h.1 : ℂ) * w.1)
        rw [Circle.coe_mul, mul_assoc]
      · change ((g.2 * h.2 : Circle) : ℂ) * w.2.1 = (g.2 : ℂ) * ((h.2 : ℂ) * w.2.1)
        rw [Circle.coe_mul, mul_assoc]
      · change (((g.1 * h.1 * (g.2 * h.2))⁻¹ : Circle) : ℂ) * w.2.2 =
          (((g.1 * g.2)⁻¹ : Circle) : ℂ) * ((((h.1 * h.2)⁻¹ : Circle) : ℂ) * w.2.2)
        have h1' : (g.1 * h.1 * (g.2 * h.2))⁻¹ = (g.1 * g.2)⁻¹ * (h.1 * h.2)⁻¹ := by
          apply Subtype.ext
          simp only [Circle.coe_inv, Circle.coe_mul]
          ring
        rw [h1', Circle.coe_mul, mul_assoc]
  }
  letI := act
  have hcont_coe : Continuous (fun c : Circle => (c : ℂ)) := continuous_subtype_val
  haveI : ContinuousSMul (Circle × Circle) (ℂ × ℂ × ℂ) := ⟨by
    change Continuous (fun p : (Circle × Circle) × (ℂ × ℂ × ℂ) =>
      ((p.1.1 : ℂ) * p.2.1, (p.1.2 : ℂ) * p.2.2.1, ((p.1.1 * p.1.2)⁻¹ : Circle) * p.2.2.2))
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact (hcont_coe.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_fst.comp continuous_snd)
    · exact (hcont_coe.comp (continuous_snd.comp continuous_fst)).mul
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
    · have h3 : Continuous (fun p : (Circle × Circle) × (ℂ × ℂ × ℂ) =>
          (p.1.1 * p.1.2)⁻¹) :=
        ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst)).inv
      exact (hcont_coe.comp h3).mul
        (continuous_snd.comp (continuous_snd.comp continuous_snd))⟩
  have hinv' : ∀ t : ℝ, ∀ w ∈ L, (Circle.exp (b * t), Circle.exp (t / b)) • w ∈ L := by
    intro t w hw
    have hexp : (Circle.exp (b * t) * Circle.exp (t / b))⁻¹ = Circle.exp (-(b + 1 / b) * t) := by
      rw [← Circle.exp_add, ← Circle.exp_neg]
      congr 1
      ring
    change ((Circle.exp (b * t) : ℂ) * w.1, (Circle.exp (t / b) : ℂ) * w.2.1,
      ((Circle.exp (b * t) * Circle.exp (t / b))⁻¹ : Circle) * w.2.2) ∈ L
    rw [hexp]
    exact hinv t w hw
  exact (h1 (ℂ × ℂ × ℂ)).1 L hL hinv' (u, v) z hz

end MO298403

theorem OMA.solution : type_of% @OMA.S_mo_298403.main := by
  intro b hb
  exact ⟨MO298403.dense_flow_iff b hb,
    MO298403.flow_rational b hb,
    MO298403.torus_actions b hb⟩
