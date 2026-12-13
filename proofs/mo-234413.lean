import OMAStatements.S_mo_234413

open OMA.S_mo_234413

private lemma list_prod_map_inv_reverse {G : Type} [Group G] (l : List G) :
    (l.reverse.map (·⁻¹)).prod = l.prod⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih]
    simp [mul_inv_rev]

private lemma list_prod_map_conj {G : Type} [Group G] (h : G) (l : List G) :
    (l.map fun x => h * x * h⁻¹).prod = h * l.prod * h⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp [mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_234413.main := by
  intro G _ S hsymm hconj hgen
  have hne : ∀ g : G, {n : ℕ | ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g}.Nonempty := by
    intro g
    obtain ⟨l, hlS, hlp⟩ := hgen g
    exact ⟨l.length, l, rfl, hlS, hlp⟩
  have hinv_le : ∀ g : G, wordNorm S g⁻¹ ≤ wordNorm S g := by
    intro g
    obtain ⟨l, hlen, hlS, hlp⟩ := Nat.sInf_mem (hne g)
    refine Nat.sInf_le ⟨l.reverse.map (·⁻¹), ?_, ?_, ?_⟩
    · simp [hlen, wordNorm]
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hsymm y (hlS y (List.mem_reverse.mp hy))
    · rw [list_prod_map_inv_reverse, hlp]
  have hconj_le : ∀ g h : G, wordNorm S (h * g * h⁻¹) ≤ wordNorm S g := by
    intro g h
    obtain ⟨l, hlen, hlS, hlp⟩ := Nat.sInf_mem (hne g)
    refine Nat.sInf_le ⟨l.map (fun x => h * x * h⁻¹), ?_, ?_, ?_⟩
    · simp [hlen, wordNorm]
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hconj y (hlS y hy) h
    · rw [list_prod_map_conj, hlp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    constructor
    · intro h0
      obtain ⟨l, hlen, -, hlp⟩ := Nat.sInf_mem (hne g)
      change l.length = wordNorm S g at hlen
      rw [h0] at hlen
      have hl : l = [] := List.eq_nil_of_length_eq_zero hlen
      rw [hl, List.prod_nil] at hlp
      exact hlp.symm
    · rintro rfl
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨[], rfl, by simp, rfl⟩)
  · intro g
    exact le_antisymm (hinv_le g) (by simpa using hinv_le g⁻¹)
  · intro g h
    obtain ⟨l₁, hlen₁, hl₁S, hl₁p⟩ := Nat.sInf_mem (hne g)
    obtain ⟨l₂, hlen₂, hl₂S, hl₂p⟩ := Nat.sInf_mem (hne h)
    refine Nat.sInf_le ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
    · simp [hlen₁, hlen₂, wordNorm]
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hl₁S x h1
      · exact hl₂S x h2
    · rw [List.prod_append, hl₁p, hl₂p]
  · intro g h
    refine le_antisymm (hconj_le g h) ?_
    have hback := hconj_le (h * g * h⁻¹) h⁻¹
    have heq : h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ = g := by simp [mul_assoc]
    rwa [heq] at hback
