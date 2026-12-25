import OMAStatements.S_mo_448410
import Mathlib

namespace OMA.P_mo_448410

open OMA.S_mo_448410

end OMA.P_mo_448410

open OMA.P_mo_448410 OMA.S_mo_448410 in
theorem OMA.solution : type_of% @OMA.S_mo_448410.main := by
  intro B X Y A ι F s r L₁ L₂ η₁ η₂ m n π
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨PUnit.unit, funext fun _ => Subsingleton.elim _ _⟩⟩
  · exact ⟨fun _ _ h => congrFun h PUnit.unit, fun f => ⟨f PUnit.unit, funext fun u => by cases u; rfl⟩⟩
  · rintro ⟨hiX, hsX⟩ ⟨hiY, hsY⟩
    refine ⟨fun x₁ x₂ h => Prod.ext
      (hiX (funext fun b => congrArg Prod.fst (congrFun h b)))
      (hiY (funext fun b => congrArg Prod.snd (congrFun h b))), ?_⟩
    intro f
    rcases hsX (fun b => (f b).1) with ⟨x, hx⟩
    rcases hsY (fun b => (f b).2) with ⟨y, hy⟩
    exact ⟨(x, y), funext fun b => Prod.ext (congrFun hx b) (congrFun hy b)⟩
  · intro hF
    refine ⟨fun f₁ f₂ h => funext fun i => (hF i).1 (funext fun b => congrFun (congrFun h b) i), ?_⟩
    intro g
    choose x hx using fun i => (hF i).2 (fun b => g b i)
    exact ⟨x, funext fun b => funext fun i => congrFun (hx i) b⟩
  · rintro ⟨hiX, hsX⟩
    refine ⟨fun f₁ f₂ h => funext fun a => hiX (funext fun b => congrFun (congrFun h b) a), ?_⟩
    intro g
    choose x hx using fun a => hsX (fun b => g b a)
    exact ⟨x, funext fun b => funext fun a => congrFun (hx a) b⟩
  · rintro hrs ⟨hiY, hsY⟩
    refine ⟨fun x₁ x₂ h => ?_, ?_⟩
    · have : s x₁ = s x₂ := hiY (funext fun b => congrArg s (congrFun h b))
      simpa [hrs] using congrArg r this
    · intro f
      rcases hsY (s ∘ f) with ⟨y, hy⟩
      refine ⟨r y, funext fun b => ?_⟩
      have hb := congrArg r (congrFun hy b)
      simpa [hrs] using hb
  · rintro ⟨b₀⟩
    constructor
    · rintro ⟨_, hs⟩ f
      rcases hs f with ⟨x, hx⟩
      exact ⟨x, fun b => (congrFun hx b).symm⟩
    · intro hall
      refine ⟨fun x₁ x₂ h => congrFun h b₀, fun f => ?_⟩
      rcases hall f with ⟨x, hx⟩
      exact ⟨x, funext fun b => (hx b).symm⟩
  · rintro ⟨b₀⟩ hnt
    classical
    constructor
    · rintro ⟨_, hs⟩
      constructor
      intro x₁ x₂
      rcases exists_ne b₀ with ⟨b₁, hne⟩
      rcases hs (fun b => if b = b₀ then x₁ else x₂) with ⟨x, hx⟩
      have h0 : x = x₁ := by simpa using congrFun hx b₀
      have h1 : x = x₂ := by simpa [hne] using congrFun hx b₁
      exact h0.symm.trans h1
    · intro hsub
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => ⟨f b₀, funext fun _ => Subsingleton.elim _ _⟩⟩
  · intro h1 h2 hu1 hu2
    rcases (hu1 L₂ h2).2 η₂ with ⟨g, hg⟩
    rcases (hu2 L₁ h1).2 η₁ with ⟨k, hk⟩
    have hg' : g ∘ η₁ = η₂ := hg
    have hk' : k ∘ η₂ = η₁ := hk
    have hkg : k ∘ g = id := (hu1 L₁ h1).1 (by
      change (k ∘ g) ∘ η₁ = id ∘ η₁
      rw [Function.comp_assoc, hg', hk']; rfl)
    have hgk : g ∘ k = id := (hu2 L₂ h2).1 (by
      change (g ∘ k) ∘ η₂ = id ∘ η₂
      rw [Function.comp_assoc, hk', hg']; rfl)
    exact ⟨⟨g, k, fun x => congrFun hkg x, fun y => congrFun hgk y⟩⟩
  · intro hmn hm k hk
    exact hm k (lt_of_le_of_lt hmn hk)
  · refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
    · intro k hk; unfold profKZ2; rw [if_neg (by omega)]
    · intro h; have := h 2 (by norm_num); simp [profKZ2] at this
    · intro k hk; unfold profS3; rw [if_neg (by omega)]
    · intro h; have := h 3 (by norm_num); simp [profS3] at this
