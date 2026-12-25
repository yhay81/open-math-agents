import OMAStatements.S_mo_166016
import Mathlib

open OMA.S_mo_166016

theorem OMA.solution : type_of% @OMA.S_mo_166016.main := by
  intro G V _ _ X hadj S hS v
  have hreach_smul : ∀ (g : G) (a b : V), X.Reachable a b → X.Reachable (g • a) (g • b) := by
    intro g a b ⟨p⟩
    exact ⟨p.map ⟨fun u => g • u, fun {u w} h => hadj g u w h⟩⟩
  constructor
  · intro hconn
    refine ⟨fun u => ⟨1, ?_⟩, fun s _ => hconn.preconnected v (s • v)⟩
    rw [one_smul]
    exact hconn.preconnected v u
  · rintro ⟨horb, hgen⟩
    have hGv : ∀ g : G, X.Reachable v (g • v) := by
      intro g
      have hmem : g ∈ Subgroup.closure S := by rw [hS]; trivial
      refine Subgroup.closure_induction (p := fun x _ => X.Reachable v (x • v))
        (fun s hs => hgen s hs)
        (by rw [one_smul])
        (fun x y _ _ hx hy => by
          rw [mul_smul]
          exact hx.trans (hreach_smul x v (y • v) hy))
        (fun x _ hx => by
          have h := hreach_smul x⁻¹ v (x • v) hx
          rw [inv_smul_smul] at h
          exact h.symm)
        hmem
    have hfromV : ∀ u : V, X.Reachable v u := by
      intro u
      obtain ⟨g, hg⟩ := horb u
      have h := hreach_smul g⁻¹ v (g • u) hg
      rw [inv_smul_smul] at h
      exact (hGv g⁻¹).trans h
    haveI : Nonempty V := ⟨v⟩
    exact ⟨fun u w => (hfromV u).symm.trans (hfromV w)⟩
