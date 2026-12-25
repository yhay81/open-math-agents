import OMAStatements.S_mo_448222
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448222.main := by
  intro R _ ι S _ f P hP hcov hcompat
  let Q : Ideal R :=
    { carrier := {x : R | ∃ i a, f i a = x ∧ a ∈ P i}
      add_mem' := by
        intro x y ⟨i, a, ha, haP⟩ ⟨j, b, hb, hbP⟩
        rcases hcov x y with ⟨k, a', b', ha', hb'⟩
        have ha'P : a' ∈ P k := (hcompat i k a a' (ha.trans ha'.symm)).mp haP
        have hb'P : b' ∈ P k := (hcompat j k b b' (hb.trans hb'.symm)).mp hbP
        exact ⟨k, a' + b', by rw [map_add, ha', hb'], (P k).add_mem ha'P hb'P⟩
      zero_mem' := by
        rcases hcov 0 0 with ⟨i, _, _, _, _⟩
        exact ⟨i, 0, map_zero (f i), (P i).zero_mem⟩
      smul_mem' := by
        intro c x ⟨i, a, ha, haP⟩
        rcases hcov c x with ⟨k, c', a', hc', ha'⟩
        have ha'P : a' ∈ P k := (hcompat i k a a' (ha.trans ha'.symm)).mp haP
        exact ⟨k, c' * a', by rw [map_mul, hc', ha']; rfl, (P k).mul_mem_left c' ha'P⟩ }
  have hcomap : ∀ i, Q.comap (f i) = P i := by
    intro i
    ext a
    constructor
    · intro ⟨j, b, hb, hbP⟩
      exact (hcompat j i b a hb).mp hbP
    · intro ha
      exact ⟨i, a, rfl, ha⟩
  have hQprime : Q.IsPrime := by
    constructor
    · intro htop
      rcases hcov 1 1 with ⟨i, _, _, _, _⟩
      have h1 : (1 : R) ∈ Q := by rw [htop]; trivial
      have : (1 : S i) ∈ P i := by
        rw [← hcomap i]; simpa [Ideal.mem_comap] using h1
      exact (hP i).ne_top ((Ideal.eq_top_iff_one (P i)).mpr this)
    · intro x y hxy
      rcases hcov x y with ⟨k, a, b, rfl, rfl⟩
      have hmem : a * b ∈ P k := by
        rw [← hcomap k]
        simpa [Ideal.mem_comap, map_mul] using hxy
      rcases (hP k).mem_or_mem hmem with ha | hb
      · left; exact ⟨k, a, rfl, ha⟩
      · right; exact ⟨k, b, rfl, hb⟩
  refine ⟨Q, ⟨hQprime, hcomap⟩, ?_⟩
  intro Q' ⟨_, hQ'comap⟩
  ext x
  rcases hcov x x with ⟨i, a, _, rfl, _⟩
  have h1 : f i a ∈ Q' ↔ a ∈ P i := by rw [← hQ'comap i]; rfl
  have h2 : f i a ∈ Q ↔ a ∈ P i := by rw [← hcomap i]; rfl
  rw [h1, h2]
