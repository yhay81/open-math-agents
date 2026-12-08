import OMAStatements.S_mo_362283
import Mathlib.LinearAlgebra.Prod

open OMA.S_mo_362283

theorem OMA.solution : type_of% @OMA.S_mo_362283.main := by
  intro R _ F _ _ Fmap hid hcomp hzero A B _ _ _ _
  let p := crossProj F Fmap A B
  let s := crossSect F Fmap A B
  have hps : p.comp s = LinearMap.id := by
    refine LinearMap.ext fun ⟨a, b⟩ => Prod.ext ?_ ?_
    · simp only [p, s, crossProj, crossSect, LinearMap.comp_apply, LinearMap.prod_apply,
        LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply,
        map_add, Prod.fst_add, Prod.snd_add, Function.prod_apply]
      have h1 : Fmap (LinearMap.fst R A B) (Fmap (LinearMap.inl R A B) a) = a := by
        have hc := hcomp A (A × B) A (LinearMap.fst R A B) (LinearMap.inl R A B)
        have hfl : (LinearMap.fst R A B).comp (LinearMap.inl R A B) = LinearMap.id := by
          ext x; rfl
        rw [hfl, hid] at hc
        exact congrArg (fun f => f a) hc.symm
      have h2 : Fmap (LinearMap.fst R A B) (Fmap (LinearMap.inr R A B) b) = 0 := by
        have hc := hcomp B (A × B) A (LinearMap.fst R A B) (LinearMap.inr R A B)
        have hfr : (LinearMap.fst R A B).comp (LinearMap.inr R A B) = 0 := by
          ext x; rfl
        rw [hfr, hzero] at hc
        exact congrArg (fun f => f b) hc.symm
      rw [h1, h2, add_zero]
    · simp only [p, s, crossProj, crossSect, LinearMap.comp_apply, LinearMap.prod_apply,
        LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply,
        map_add, Prod.fst_add, Prod.snd_add, Function.prod_apply]
      have h1 : Fmap (LinearMap.snd R A B) (Fmap (LinearMap.inl R A B) a) = 0 := by
        have hc := hcomp A (A × B) B (LinearMap.snd R A B) (LinearMap.inl R A B)
        have hsl : (LinearMap.snd R A B).comp (LinearMap.inl R A B) = 0 := by
          ext x; rfl
        rw [hsl, hzero] at hc
        exact congrArg (fun f => f a) hc.symm
      have h2 : Fmap (LinearMap.snd R A B) (Fmap (LinearMap.inr R A B) b) = b := by
        have hc := hcomp B (A × B) B (LinearMap.snd R A B) (LinearMap.inr R A B)
        have hsr : (LinearMap.snd R A B).comp (LinearMap.inr R A B) = LinearMap.id := by
          ext x; rfl
        rw [hsr, hid] at hc
        exact congrArg (fun f => f b) hc.symm
      rw [h1, h2, zero_add]
  have hps_apply : ∀ y, p (s y) = y := fun y => congrArg (fun f => f y) hps
  refine ⟨hps, ?_, ?_⟩
  · refine ⟨{
      toFun := fun x => (p x, ⟨x - s (p x), by
        rw [LinearMap.mem_ker]
        change p (x - s (p x)) = 0
        rw [map_sub, hps_apply, sub_self]⟩)
      map_add' := fun x y => by
        ext <;> simp [map_add, sub_add_sub_comm]
      map_smul' := fun r x => by
        ext <;> simp [map_smul, smul_sub]
      invFun := fun z => s z.1 + z.2.1
      left_inv := fun x => by
        simp [add_sub_cancel]
      right_inv := fun ⟨y, ⟨k, hk⟩⟩ => by
        have hpk : p k = 0 := LinearMap.mem_ker.mp hk
        ext
        · simp [map_add, hps_apply, hpk]
        · simp [map_add, hps_apply, hpk]
        · simp [map_add, hps_apply, hpk]
    }⟩
  · constructor
    · intro hbij
      exact LinearMap.ker_eq_bot.mpr hbij.1
    · intro hker
      refine ⟨LinearMap.ker_eq_bot.mp hker, fun y => ⟨s y, hps_apply y⟩⟩
