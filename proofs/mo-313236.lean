import OMAStatements.S_mo_313236
import Mathlib

namespace OMA.P_mo_313236

open OMA.S_mo_313236

noncomputable section

def halfUnit : unitInterval := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩

def tentVal (x t : unitInterval) : unitInterval :=
  ⟨4 * (x : ℝ) * (t : ℝ) * (1 - (t : ℝ)), by
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    positivity, by
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    have hquad : 4 * (t : ℝ) * (1 - (t : ℝ)) ≤ 1 := by
      nlinarith [sq_nonneg (2 * (t : ℝ) - 1)]
    have hquad0 : 0 ≤ 4 * (t : ℝ) * (1 - (t : ℝ)) := by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      positivity
    calc 4 * (x : ℝ) * (t : ℝ) * (1 - (t : ℝ))
        = (x : ℝ) * (4 * (t : ℝ) * (1 - (t : ℝ))) := by ring
      _ ≤ 1 * 1 := mul_le_mul hx1 hquad hquad0 (by norm_num)
      _ = 1 := one_mul 1⟩

lemma continuous_tentVal : Continuous (fun p : unitInterval × unitInterval => tentVal p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  fun_prop

def tentLoop (x : unitInterval) : S_mo_313236.LoopSpace unitInterval 0 :=
  ⟨⟨fun t => tentVal x t, continuous_tentVal.comp (continuous_const.prodMk continuous_id)⟩,
    by apply Subtype.ext; simp [tentVal],
    by apply Subtype.ext; simp [tentVal]⟩

lemma tentLoop_zero : tentLoop 0 = constLoop (0 : unitInterval) := by
  apply Subtype.ext
  ext t
  simp [tentLoop, tentVal, constLoop]

lemma tentLoop_eval_half (x : unitInterval) : (tentLoop x).1 halfUnit = x := by
  apply Subtype.ext
  change 4 * (x : ℝ) * ((1 : ℝ) / 2) * (1 - (1 : ℝ) / 2) = (x : ℝ)
  ring

def tentMap : C(unitInterval, S_mo_313236.LoopSpace unitInterval 0) :=
  ⟨tentLoop, by
    refine Continuous.subtype_mk ?_ _
    exact ContinuousMap.continuous_of_continuous_uncurry _ continuous_tentVal⟩

instance instT2LoopSpace {X : Type*} [TopologicalSpace X] [T2Space X] {x₀ : X} :
    T2Space (S_mo_313236.LoopSpace X x₀) :=
  (inferInstance : T2Space { γ : C(unitInterval, X) // γ 0 = x₀ ∧ γ 1 = x₀ })

lemma isClosedEmbedding_tentMap : Topology.IsClosedEmbedding tentMap := by
  have hcont : Continuous tentMap := tentMap.continuous
  have hinj : Function.Injective tentMap := by
    intro x y h
    have h' : (tentLoop x).1 halfUnit = (tentLoop y).1 halfUnit := congrArg (fun γ => γ.1 halfUnit) h
    rw [tentLoop_eval_half, tentLoop_eval_half] at h'
    exact h'
  exact hcont.isClosedEmbedding hinj

def boolTentMap : C(Bool, S_mo_313236.LoopSpace unitInterval 0) :=
  ⟨fun b => if b then tentLoop 1 else tentLoop 0, continuous_of_discreteTopology⟩

lemma isClosedEmbedding_boolTentMap : Topology.IsClosedEmbedding boolTentMap := by
  have hcont : Continuous boolTentMap := boolTentMap.continuous
  have hinj : Function.Injective boolTentMap := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exfalso
      have h := congrArg (fun γ => ((γ.1 halfUnit : unitInterval) : ℝ)) hab
      simp [boolTentMap, tentLoop_eval_half] at h
    · exfalso
      have h := congrArg (fun γ => ((γ.1 halfUnit : unitInterval) : ℝ)) hab
      simp [boolTentMap, tentLoop_eval_half] at h
    · rfl
  exact hcont.isClosedEmbedding hinj

def unitLoopMap (X : Type) [TopologicalSpace X] [T2Space X] (x₀ : X) :
    C(Unit, S_mo_313236.LoopSpace X x₀) :=
  ⟨fun _ => constLoop x₀, continuous_const⟩

lemma isClosedEmbedding_unitLoopMap (X : Type) [TopologicalSpace X] [T2Space X] (x₀ : X) :
    Topology.IsClosedEmbedding (unitLoopMap X x₀) :=
  (unitLoopMap X x₀).continuous.isClosedEmbedding (fun _ _ _ => rfl)

def specS : Prespectrum where
  space n := match n with | 0 => Bool | _ + 1 => unitInterval
  top n := match n with | 0 => inferInstance | _ + 1 => inferInstance
  compact n := match n with | 0 => inferInstance | _ + 1 => inferInstance
  t2 n := match n with | 0 => inferInstance | _ + 1 => inferInstance
  base n := match n with | 0 => false | _ + 1 => 0
  adj n := match n with
    | 0 => boolTentMap
    | _ + 1 => tentMap
  adj_base n := match n with
    | 0 => by exact tentLoop_zero
    | _ + 1 => by exact tentLoop_zero

def specS' : Prespectrum where
  space n := match n with | 0 => Unit | _ + 1 => unitInterval
  top n := match n with | 0 => inferInstance | _ + 1 => inferInstance
  compact n := match n with | 0 => inferInstance | _ + 1 => inferInstance
  t2 n := match n with | 0 => inferInstance | _ + 1 => inferInstance
  base n := match n with | 0 => () | _ + 1 => 0
  adj n := match n with
    | 0 => unitLoopMap unitInterval 0
    | _ + 1 => tentMap
  adj_base n := match n with
    | 0 => rfl
    | _ + 1 => by exact tentLoop_zero

def specZero : Prespectrum where
  space _ := Unit
  top _ := inferInstance
  compact _ := inferInstance
  t2 _ := inferInstance
  base _ := ()
  adj _ := unitLoopMap Unit ()
  adj_base _ := rfl

def specPush : Prespectrum where
  space n := match n with | 0 => Bool | _ + 1 => Unit
  top n := match n with | 0 => inferInstance | _ + 1 => inferInstance
  compact n := match n with | 0 => inferInstance | _ + 1 => inferInstance
  t2 n := match n with | 0 => inferInstance | _ + 1 => inferInstance
  base n := match n with | 0 => false | _ + 1 => ()
  adj n := match n with
    | 0 => ⟨fun _ => constLoop (), continuous_const⟩
    | _ + 1 => unitLoopMap Unit ()
  adj_base n := match n with
    | 0 => rfl
    | _ + 1 => rfl

def homF : PrespectrumHom specS' specZero where
  level _ := ContinuousMap.const _ ()
  map_base _ := rfl
  comm_adj _ _ := by
    apply Subtype.ext; ext t; rfl

def homG : PrespectrumHom specS' specS where
  level n := match n with
    | 0 => ContinuousMap.const Unit false
    | _ + 1 => ContinuousMap.id unitInterval
  map_base n := match n with | 0 => rfl | _ + 1 => rfl
  comm_adj n x := match n with
    | 0 => by
      apply Subtype.ext; ext t
      change ((tentLoop 0).1 t : unitInterval) = 0
      rw [tentLoop_zero]; rfl
    | _ + 1 => by
      apply Subtype.ext; ext t; rfl

def homIB : PrespectrumHom specZero specPush where
  level n := match n with
    | 0 => ContinuousMap.const Unit false
    | _ + 1 => ContinuousMap.id Unit
  map_base n := match n with | 0 => rfl | _ + 1 => rfl
  comm_adj n x := match n with
    | 0 => by apply Subtype.ext; ext t; rfl
    | _ + 1 => by apply Subtype.ext; ext t; rfl

def homIC : PrespectrumHom specS specPush where
  level n := match n with
    | 0 => ContinuousMap.id Bool
    | _ + 1 => ContinuousMap.const unitInterval ()
  map_base n := match n with | 0 => rfl | _ + 1 => rfl
  comm_adj n x := match n with
    | 0 => by apply Subtype.ext; ext t; rfl
    | _ + 1 => by apply Subtype.ext; ext t; rfl

lemma hom_ext {E F : Prespectrum} {u v : PrespectrumHom E F}
    (h : ∀ n x, u.level n x = v.level n x) : u = v := by
  cases u; cases v
  congr 1
  funext n
  ext x
  exact h n x

end

end OMA.P_mo_313236

open OMA.S_mo_313236 OMA.P_mo_313236

theorem OMA.solution : type_of% @OMA.S_mo_313236.main := by
  refine ⟨specS', specZero, specS, specPush, homF, homG, homIB, homIC, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact isClosedEmbedding_unitLoopMap unitInterval 0
    | succ _ => exact isClosedEmbedding_tentMap
  · intro n
    exact isClosedEmbedding_unitLoopMap Unit ()
  · intro n
    cases n with
    | zero => exact isClosedEmbedding_boolTentMap
    | succ _ => exact isClosedEmbedding_tentMap
  · refine ⟨?_, ?_⟩
    · apply hom_ext
      intro n x
      cases n <;> rfl
    · intro Z uB uC hcomm
      have hC_const : ∀ n (x : unitInterval), uC.level (n + 1) x = Z.base (n + 1) := by
        intro n x
        have h := congrArg (fun (m : PrespectrumHom specS' Z) => m.level (n + 1) x) hcomm
        have hB := uB.map_base (n + 1)
        have h' : uC.level (n + 1) x = uB.level (n + 1) () := h.symm
        exact h'.trans hB
      let h : PrespectrumHom specPush Z :=
        { level := fun n => match n with
            | 0 => uC.level 0
            | m + 1 => ContinuousMap.const Unit (Z.base (m + 1))
          map_base := fun n => match n with
            | 0 => uC.map_base 0
            | _ + 1 => rfl
          comm_adj := fun n x => match n with
            | 0 => by
              apply Subtype.ext
              ext t
              have h1 := congrArg (fun γ => γ.1 t) (uC.comm_adj 0 x)
              change ((Z.adj 0 (uC.level 0 x)).1 t) = Z.base 1
              simp only [mapLoop, ContinuousMap.comp_apply] at h1
              rw [h1]
              exact hC_const 0 _
            | m + 1 => by
              apply Subtype.ext
              ext t
              change ((Z.adj (m + 1) (Z.base (m + 1))).1 t) = Z.base (m + 2)
              rw [Z.adj_base (m + 1)]
              rfl }
      refine ⟨h, ⟨?_, ?_⟩, ?_⟩
      · apply hom_ext
        intro n x
        cases n with
        | zero =>
          cases x
          exact (uC.map_base 0).trans (uB.map_base 0).symm
        | succ m =>
          cases x
          exact (uB.map_base (m + 1)).symm
      · apply hom_ext
        intro n x
        cases n with
        | zero => rfl
        | succ m => exact (hC_const m x).symm
      · intro h' ⟨hhB, hhC⟩
        apply hom_ext
        intro n x
        cases n with
        | zero =>
          exact congrArg (fun (m : PrespectrumHom specS Z) => m.level 0 x) hhC
        | succ m =>
          cases x
          have h1 := congrArg (fun (m' : PrespectrumHom specZero Z) => m'.level (m + 1) ()) hhB
          exact h1.trans (uB.map_base (m + 1))
  · intro hinc
    have hinj := (hinc 0).injective
    have heq : specPush.adj 0 false = specPush.adj 0 true := rfl
    have hft : false = true := hinj heq
    exact Bool.false_ne_true hft
