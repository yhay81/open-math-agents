import OMAStatements.S_mo_477774

open OMA.S_mo_477774

private lemma parBij_ext {X Y : Type} {R S : ParBij X Y}
    (h : ∀ x y, R.rel x y ↔ S.rel x y) : R = S := by
  cases R; cases S; congr 1
  funext x y; exact propext (h x y)

theorem OMA.solution : type_of% @OMA.S_mo_477774.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y R
    refine parBij_ext fun x y => ⟨fun ⟨u, hu, hR⟩ => hu ▸ hR, fun hR => ⟨x, rfl, hR⟩⟩
  · intro X Y R
    refine parBij_ext fun x y => ⟨fun ⟨u, hR, hu⟩ => hu ▸ hR, fun hR => ⟨y, hR, rfl⟩⟩
  · intro W X Y Z R S T
    refine parBij_ext fun w z =>
      ⟨fun ⟨y, ⟨x, hR, hS⟩, hT⟩ => ⟨x, hR, y, hS, hT⟩,
       fun ⟨x, hR, y, hS, hT⟩ => ⟨y, ⟨x, hR, hS⟩, hT⟩⟩
  · intro X Y R
    refine parBij_ext fun x y => Iff.rfl
  · intro X
    refine parBij_ext fun x y => eq_comm
  · intro X Y Z R S
    refine parBij_ext fun z x =>
      ⟨fun ⟨y, hR, hS⟩ => ⟨y, hS, hR⟩, fun ⟨y, hS, hR⟩ => ⟨y, hR, hS⟩⟩
  · intro X Y R
    refine parBij_ext fun x y => ?_
    constructor
    · rintro ⟨x', ⟨y', hxy', hx'y'⟩, hx'y⟩
      have hx : x = x' := R.injective x x' y' hxy' hx'y'
      exact hx ▸ hx'y
    · intro hxy
      exact ⟨x, ⟨y, hxy, hxy⟩, hxy⟩
  · intro X Y Z R S
    refine parBij_ext fun x₁ x₂ => ?_
    constructor
    · rintro ⟨u, ⟨y, h1, h2⟩, ⟨z, h3, h4⟩⟩
      have hu1 : x₁ = u := R.injective x₁ u y h1 h2
      have hu2 : u = x₂ := S.injective u x₂ z h3 h4
      subst hu1; subst hu2
      exact ⟨x₁, ⟨z, h3, h3⟩, ⟨y, h1, h1⟩⟩
    · rintro ⟨u, ⟨z, h1, h2⟩, ⟨y, h3, h4⟩⟩
      have hu1 : x₁ = u := S.injective x₁ u z h1 h2
      have hu2 : u = x₂ := R.injective u x₂ y h3 h4
      subst hu1; subst hu2
      exact ⟨x₁, ⟨y, h3, h3⟩, ⟨z, h1, h1⟩⟩
