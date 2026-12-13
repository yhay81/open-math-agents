import OMAStatements.S_mo_477361

/-!
# Proof of the co-Yoneda (density) coend universal property

Given a cowedge `β`, define `u : F.obj a → X` by `u y = β a (𝟙 a, y)`.
Dinaturality and `v ≫ 𝟙 a = v` yield `u (F.map v x) = β h (v, x)`.
Uniqueness follows by evaluating any factorization at `h = a` and `v = 𝟙 a`, using
`F.map (𝟙 a) y = y`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_477361.main := by
  intro C _ F a X β hdinat
  refine ⟨fun y => β a (𝟙 a, y), ?_, ?_⟩
  · intro h v x
    dsimp only
    rw [hdinat h a v (𝟙 a) x, Category.comp_id]
  · intro u' hu'
    funext y
    have hid : F.map (𝟙 a) y = y := by simp
    have h := hu' a (𝟙 a) y
    rw [hid] at h
    exact h
