import OMAStatements.S_mo_233747

-- Problem: Product of orthogonal factorization systems (MathOverflow 233747)
-- Upstream: statements/mo-233747.lean (OMA.S_mo_233747.main)
-- Credit: @yhay81

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_233747.main := by
  intro A _ B _ E M U V hEM hUV
  rcases hEM with ⟨hEM_fac, hEM_orth⟩
  rcases hUV with ⟨hUV_fac, hUV_orth⟩
  constructor
  · intro X Y f
    obtain ⟨Z₁, e₁, m₁, he₁, hm₁, hfac₁⟩ := hEM_fac (Prod.fst f)
    obtain ⟨Z₂, e₂, m₂, he₂, hm₂, hfac₂⟩ := hUV_fac (Prod.snd f)
    refine ⟨(Z₁, Z₂), (e₁, e₂), (m₁, m₂), ⟨he₁, he₂⟩, ⟨hm₁, hm₂⟩, ?_⟩
    exact Prod.ext hfac₁ hfac₂
  · intro X Y Z W e m u v he hm hsq
    have hsq₁ : Prod.fst e ≫ Prod.fst v = Prod.fst u ≫ Prod.fst m := congrArg Prod.fst hsq
    have hsq₂ : Prod.snd e ≫ Prod.snd v = Prod.snd u ≫ Prod.snd m := congrArg Prod.snd hsq
    obtain ⟨d₁, ⟨hd₁l, hd₁r⟩, hd₁u⟩ :=
      hEM_orth (Prod.fst e) (Prod.fst m) (Prod.fst u) (Prod.fst v) he.1 hm.1 hsq₁
    obtain ⟨d₂, ⟨hd₂l, hd₂r⟩, hd₂u⟩ :=
      hUV_orth (Prod.snd e) (Prod.snd m) (Prod.snd u) (Prod.snd v) he.2 hm.2 hsq₂
    refine ⟨(d₁, d₂), ⟨Prod.ext hd₁l hd₂l, Prod.ext hd₁r hd₂r⟩, ?_⟩
    intro d' ⟨hd'l, hd'r⟩
    exact Prod.ext
      (hd₁u (Prod.fst d') ⟨congrArg Prod.fst hd'l, congrArg Prod.fst hd'r⟩)
      (hd₂u (Prod.snd d') ⟨congrArg Prod.snd hd'l, congrArg Prod.snd hd'r⟩)
